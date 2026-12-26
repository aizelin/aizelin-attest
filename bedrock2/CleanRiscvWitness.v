(** Les prémisses d'[attest_clean_riscv] sont satisfaisables : [clean_riscv_non_vide] exhibe un état concret de la
    machine riscv-coq (image et enveloppe, pile de [frame_bytes] octets non nulle, registres de travail non nuls)
    auquel le théorème s'applique ; puis deux cas fautifs (pile plus courte d'un mot, code absent). *)
From Stdlib Require Import ZArith List String Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.OfListWord.
Require Import coqutil.Byte coqutil.Word.LittleEndianList coqutil.Map.Interface.
Require Import compiler.ExprImp compiler.Pipeline compiler.util.Common.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Spec.LeakageOfInstr.
Require Import compiler.MemoryLayout compiler.StringNameGen compiler.MMIO bedrock2.FE310CSemantics.
Require Import coqutil.Map.SortedList coqutil.Map.SortedListZ coqutil.Map.SortedListWord.
Require Import bedrock2.Syntax bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.MetricLeakageSemantics.
Require Import bedrock2.LeakageWeakestPrecondition bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars.
Require Import bedrock2.MetricLogging bedrock2.footpr.
Require compiler.FlatToRiscvCommon compiler.LowerPipeline compiler.SeparationLogic.
From AizelinSB Require Import Sha512Bits Sha512Code Sha512Mem Sha512Prims Sha512Sched Sha512Compress Sha512Loop Sha512Tail Sha512Main DiceMain.
From AizelinSB Require Sha512.
From Attest Require Encodage Instance.
From AizelinHmac Require Import HmacCode HmacMain HmacClosed ReportCode ReportMain ReportClosed MeasureCode MeasureMain MeasureClosed WipeCode WipeMain WipeRiscvWitness FullCode FullMain FullClosed FullSize FullRiscv FullRiscvWitness CleanCode CleanRiscv.
Import ListNotations.
Open Scope Z_scope. Open Scope string_scope. Open Scope list_scope.
Local Existing Instance coqutil.Map.SortedListString.map.
Local Existing Instance coqutil.Map.SortedListString.ok.
Local Existing Instance ReportClosed.mem32.
Local Existing Instance ReportClosed.mem32_ok.
Local Existing Instance FullRiscv.localsL32.
Local Existing Instance FullRiscv.localsL32_ok.
Local Instance RV32I_bitwidth : FlatToRiscvCommon.bitwidth_iset 32 RV32IM := eq_refl.

Local Notation at0 z := (bits.of_Z 32 z).

Local Notation bytes_of is_ := (flat_map (fun i => LittleEndianList.le_split 4 (encode i)) is_) (only parsing).
Local Notation arr := (array ptsto (bits.of_Z 32 1)).
(* Longueur du message signé par l'exemple. *)
Local Notation msglen := (List.length (EN.message E.dom E.nonce (EN.SHA512 E.image) E.out)).

Lemma all_valid_clean : Forall (fun i => verify i RV32IM) clean_instrs.
Proof.
  unfold clean_instrs. apply Forall_app. split; [exact all_valid|].
  apply Forall_forall. intros i Hi.
  assert (A : Forall (fun i => verify i RV32IM) wrapper).
  { unfold wrapper, wrap_call, wrap_stack, wrap_regs, wrap_ret, scrubbed. cbn [seq List.map app].
    repeat (apply Forall_nil || apply Forall_cons).
    all: vm_compute; repeat split; try discriminate; try reflexivity; auto. }
  exact (proj1 (Forall_forall _ _) A i Hi).
Qed.

Lemma avail_clean (l : list Init.Byte.byte) : Z.of_nat (List.length l) = 600 ->
  LowerPipeline.mem_available (at0 0x200000) (at0 0x200258) (map.of_list_word_at (at0 0x200000) l : ReportClosed.mem32).
Proof.
  intros Hl. unfold LowerPipeline.mem_available. exists l. apply sep_emp_l. split.
  - rewrite Hl. reflexivity.
  - unfold LowerPipeline.ptsto_bytes. eapply (proj2 (Array.array1_iff_eq_of_list_word_at (at0 0x200000) l _ _)). reflexivity.
  Unshelve. rewrite Hl. discriminate.
Qed.

(* Au départ : image et enveloppe chargées, pile de [frame_bytes] octets à 0xaa, registres de travail non nuls,
   appel en cours. À l'arrivée : retour, résultat dans [a0], pile et registres de travail à zéro, tag. *)
Theorem clean_riscv_non_vide : exists (initial : MetricRiscvMachine) (d buf ob out kp ws ai len : bits 32)
    (mH : ReportClosed.mem32),
  LowerPipeline.machine_ok (at0 0x100000) (at0 0x200000) (at0 0x200258) clean_instrs mH (emp True) (emp True) initial /\
  getPc initial = at0 (0x100000 + clean_pos) /\
  map.get (getRegs initial) RegisterNames.ra = Some (at0 0x300000) /\
  LowerPipeline.arg_regs_contain (getRegs initial) [d; buf; ob; out; kp; ws] /\
  (exists R, (arr (at0 0x200000) (repeat Byte.xaa 600) * R)%sep (getMem initial)) /\
  Forall (fun r => exists v, map.get (getRegs initial) r = Some v /\ v <> at0 0) scrubbed /\
  (exists R, (arr buf (repeat Byte.xaa (128 + msglen)) * arr ob obuf0 * arr ws work0 * arr ai E.image *
              arr out out0 * R)%sep mH) /\
  Zmod.unsigned len = Z.of_nat msglen /\
  FlatToRiscvCommon.runsTo initial (fun final : MetricRiscvMachine =>
    getPc final = at0 0x300000 /\
    map.get (getRegs final) 10 = Some len /\
    map.get (getRegs final) 1 = Some (at0 0x300000) /\
    map.get (getRegs final) 2 = Some (at0 0x200258) /\
    Forall (fun r => map.get (getRegs final) r = Some (at0 0)) scrubbed /\
    (exists R, (arr (at0 0x200000) (repeat Byte.x00 600) * R)%sep (getMem final)) /\
    exists mH' R',
      LowerPipeline.machine_ok (at0 0x100000) (at0 0x200000) (at0 0x200258) clean_instrs mH' (emp True) (emp True) final /\
      (arr buf (zeros (128 + msglen)) * arr ob (zeros 192) * arr ws (zeros 1024) * arr ai E.image *
       arr out (EN.HMAC E.key (EN.message E.dom E.nonce (EN.SHA512 E.image) E.out)) * R')%sep mH').
Proof.
  set (hs := repeat Byte.xaa 64).
  set (pre := repeat Byte.xaa 128).
  set (old := repeat Byte.xaa (96 + List.length E.dom + List.length E.nonce + List.length E.out)).
  assert (Hh : List.length hs = 64%nat) by apply repeat_length.
  assert (Hpre : List.length pre = 128%nat) by apply repeat_length.
  assert (Hol : List.length old = (96 + List.length E.dom + List.length E.nonce + List.length E.out)%nat)
    by apply repeat_length.
  assert (Hbig : Z.of_nat (List.length E.key) + Z.of_nat (List.length E.dom) + Z.of_nat (List.length E.nonce) +
                 Z.of_nat (List.length E.out) + Z.of_nat (List.length E.image) < 2 ^ 30) by (vm_compute; reflexivity).
  assert (Hks : List.length ks0 = 80%nat) by (vm_compute; reflexivity).
  assert (HK : vals ks0 = AizelinSB.Sha512.K) by (vm_compute; reflexivity).
  assert (Hk : (List.length E.key <= 128)%nat) by (apply Nat.leb_le; vm_compute; reflexivity).
  assert (Hob : List.length obuf0 = 192%nat) by reflexivity.
  assert (Ho0 : List.length out0 = 64%nat) by reflexivity.
  assert (Hw : List.length work0 = 1024%nat) by reflexivity.
  pose proof (run_layout E.key E.dom E.nonce hs E.out E.image pre old obuf0 out0 work0 ks0 Hh Hbig Hpre Hol Hob Ho0 Hw Hks)
    as L.
  set (nk := Z.of_nat (List.length E.key)). set (nd := Z.of_nat (List.length E.dom)).
  set (nn := Z.of_nat (List.length E.nonce)). set (no := Z.of_nat (List.length E.out)).
  set (ni := Z.of_nat (List.length E.image)).
  set (a_img := 44 + nk + nd + nn + 64 + no).
  set (a_buf := a_img + ni).
  set (a_ob := a_buf + (128 + (96 + nd + nn + no))).
  set (md := memr E.key E.dom E.nonce hs E.out E.image pre old obuf0 out0 work0 ks0) in *.
  assert (Md : exists c, md = map.of_list_word_at (at0 0) c /\ Z.of_nat (List.length c) < 0x20000).
  { eexists. split; [subst md; unfold memr; reflexivity|]. vm_compute. reflexivity. }
  destruct Md as (c & Emd & Lc).
  assert (Li : Z.of_nat (List.length (bytes_of clean_instrs)) = 7516) by (vm_compute; reflexivity).
  idtac "M1".
  set (mi := map.of_list_word_at (at0 0x100000) (bytes_of clean_instrs) : ReportClosed.mem32).
  set (stk := repeat Byte.xaa 600).
  assert (Ls : Z.of_nat (List.length stk) = 600) by (vm_compute; reflexivity).
  set (ms := map.of_list_word_at (at0 0x200000) stk : ReportClosed.mem32).
  assert (Ems : ms = map.of_list_word_at (at0 0x200000) stk) by reflexivity.
  idtac "M2".
  assert (D1 : map.disjoint mi ms) by (apply dj; rewrite ?Li, ?Ls; lia).
  assert (D2 : map.disjoint md mi) by (rewrite Emd; apply dj; rewrite ?Li; lia).
  assert (D3 : map.disjoint md ms) by (rewrite Emd; apply dj; rewrite ?Ls; lia).
  set (m := map.putmany (map.putmany mi ms) md).
  set (xa := List.map (fun n => at0 (0x100000 + Z.of_nat n)) (seq 0 7516)).
  set (args := [at0 0; at0 a_buf; at0 a_ob; at0 (a_ob + 192); at0 (a_ob + 192 + 64); at0 (a_ob + 192 + 64 + 640)]).
  set (rv := fun i : Z => if Z.eqb i 1 then at0 0x300000 else if Z.eqb i 2 then at0 0x200258
                          else if andb (Z.leb 10 i) (Z.ltb i 16) then nth (Z.to_nat (i - 10)) args (at0 0) else at0 0x55555555).
  set (regs := map.of_list (List.map (fun n => (Z.of_nat n, rv (Z.of_nat n))) (seq 1 31)) : localsL32).
  idtac "M3".
  set (initial := mkMetricRiscvMachine
         (mkRiscvMachine regs (at0 (0x100000 + 6836)) (at0 (0x100000 + 6840)) m xa [] (Some [])) Platform.MetricLogging.EmptyMetricLog).
  idtac "M4".
  assert (Pm : SeparationLogic.program RV32IM (at0 0x100000) clean_instrs mi).
  { apply prog_mem; [exact all_valid_clean|lia|reflexivity|]. vm_compute. reflexivity. }
  idtac "M5".
  assert (Av : LowerPipeline.mem_available (at0 0x200000) (at0 0x200258) ms).
  { rewrite Ems. apply avail_clean. exact Ls. }
  idtac "M6".
  assert (Eimg : mi = map.of_list_word_at (at0 0x100000) (bytes_of clean_instrs)) by reflexivity.
  assert (Ems0 : ms = map.of_list_word_at (at0 0x200000) stk) by exact Ems.
  clearbody mi ms md stk.
  assert (MOK : LowerPipeline.machine_ok (at0 0x100000) (at0 0x200000) (at0 0x200258) clean_instrs md (emp True) (emp True) initial).
  { unfold LowerPipeline.machine_ok. refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).  
    - idtac "M7". cbn [initial getMachine getMem].
      exists (map.putmany mi ms), md. refine (conj _ (conj _ eq_refl)).
      + split; [reflexivity|]. intros k v1 v2 H1 H2.
        rewrite map.get_putmany_dec in H1. destruct (map.get ms k) eqn:Es.
        * exact (D3 k _ _ H2 Es).
        * exact (D2 k _ _ H2 H1).
      + apply sep_emp_r. split; [|exact I]. apply sep_emp_r. split; [|exact I].
        exists mi, ms. split; [split; [reflexivity|exact D1]|]. split; assumption.
    - idtac "M8". intros x Hx. cbn [initial getMachine getXAddrs].
      assert (Q : (SeparationLogic.program RV32IM (at0 0x100000) clean_instrs * emp True)%sep mi)
        by (apply sep_emp_r; split; [exact Pm|exact I]).
      destruct (Hx mi Q) as (v & Gv). rewrite Eimg in Gv. apply range in Gv; [|lia|rewrite Li; vm_compute; reflexivity].
      unfold xa. change (In x (List.map (fun n => at0 (0x100000 + Z.of_nat n)) (seq 0 7516))).
      apply in_map_iff. exists (Z.to_nat (Zmod.unsigned x - 0x100000)). split.
      + rewrite Z2Nat.id by lia. replace (0x100000 + (Zmod.unsigned x - 0x100000)) with (Zmod.unsigned x) by lia.
        apply Zmod.of_Z_unsigned.
      + rewrite Li in Gv. apply in_seq. change 7516%nat with (Z.to_nat 7516). lia.
    - reflexivity.
    - reflexivity.
    - idtac "M9". intros r Hr. cbn [initial getMachine getRegs].
      assert (C : In r (List.map Z.of_nat (seq 1 31))).
      { apply in_map_iff. exists (Z.to_nat r). split; [lia|apply in_seq; lia]. }
      cbn [seq List.map] in C.
      repeat (destruct C as [<-|C]; [eexists; subst regs; reflexivity|]). destruct C.
    - reflexivity.
    - idtac "M10". assert (Xa : forall a, In a xa -> 0x100000 <= Zmod.unsigned a < 0x100000 + 7516).
      { intros a Ha. unfold xa in Ha. apply in_map_iff in Ha. destruct Ha as (n & <- & Hn). apply in_seq in Hn.
        assert (Z.of_nat n < 7516) by (change 7516%nat with (Z.to_nat 7516) in Hn; lia).
        rewrite bits.unsigned_of_Z_small by lia. lia. }
      assert (Safe : forall a : bits 32, MinimalMMIO.isMMIOAddr a ->
        0x20000 <= Zmod.unsigned a < 0x22000 \/ 0x10000000 <= Zmod.unsigned a).
      { intros a Ha. cbv [MinimalMMIO.isMMIOAddr] in Ha. cbn -[Zmod.unsigned Z.le Z.lt] in Ha.
        unfold isOTP, isPRCI, isGPIO0, isUART0, isSPI1 in Ha. lia. }
      split; cbn [initial getMachine getMem getXAddrs].
      + cbv [map.undef_on map.agree_on]. intros a Ha. rewrite map.get_empty. apply Safe in Ha.
        destruct (map.get m a) eqn:G; [exfalso|reflexivity].
        unfold m in G. rewrite map.get_putmany_dec in G. destruct (map.get md a) eqn:Gd.
        * rewrite Emd in Gd. apply range in Gd; lia.
        * rewrite map.get_putmany_dec in G. destruct (map.get ms a) eqn:Gs.
          -- rewrite Ems0 in Gs. apply range in Gs; lia.
          -- rewrite Eimg in G. apply range in G; lia.
      + intros a. destruct (Z_le_dec 0x100000 (Zmod.unsigned a)); [destruct (Z_lt_dec (Zmod.unsigned a) 0x101D5C)|].
        * right. intros B. apply Safe in B. lia.
        * left. intros A. apply Xa in A. lia.
        * left. intros A. apply Xa in A. lia. }
  assert (U : forall z, 0 <= z < 2 ^ 32 -> Zmod.unsigned (bits.of_Z 32 z) = z)
    by (intros; apply bits.unsigned_of_Z_small; assumption).
  assert (Hz : repeat Byte.xaa (128 + msglen) = pre ++ old) by (vm_compute; reflexivity).
  assert (HS : exists R, (arr (at0 0x200000) stk * R)%sep m).
  { destruct MOK as (HM & _). cbn [initial getMachine getMem] in HM.
    exists (eq md * SeparationLogic.program RV32IM (at0 0x100000) clean_instrs)%sep.
    assert (Q : (SeparationLogic.program RV32IM (at0 0x100000) clean_instrs * eq ms * eq md)%sep m).
    { exists (map.putmany mi ms), md. refine (conj _ (conj _ eq_refl)).
      - split; [reflexivity|]. intros k v1 v2 H1 H2. rewrite map.get_putmany_dec in H1.
        destruct (map.get ms k) eqn:Es; [exact (D3 k _ _ H2 Es)|exact (D2 k _ _ H2 H1)].
      - exists mi, ms. split; [split; [reflexivity|exact D1]|]. split; [exact Pm|reflexivity]. }
    assert (B : Lift1Prop.iff1 (arr (at0 0x200000) stk) (eq ms : ReportClosed.mem32 -> Prop)).
    { rewrite Ems0. apply bytes_at. rewrite Ls. discriminate. }
    pose proof (proj1 (sep_assoc _ _ _ m) Q) as Q1. apply sep_comm in Q1.
    pose proof (proj1 (sep_assoc _ _ _ m) Q1) as (ha & hb & Sp & Ha & Hb). exists ha, hb.
    exact (conj Sp (conj (proj2 (B ha) Ha) Hb)). }
  assert (Sc : Forall (fun r => exists v, map.get regs r = Some v /\ v <> at0 0) scrubbed).
  { unfold scrubbed. repeat (apply Forall_cons || apply Forall_nil). all: eexists; (split; [subst regs; reflexivity|]); intros E0; apply (f_equal Zmod.unsigned) in E0; vm_compute in E0;
      discriminate E0. }
  assert (Lm : Zmod.unsigned (at0 (Z.of_nat msglen)) = Z.of_nat msglen) by (vm_compute; reflexivity).
  exists initial, (at0 0), (at0 a_buf), (at0 a_ob), (at0 (a_ob + 192)), (at0 (a_ob + 192 + 64)),
    (at0 (a_ob + 192 + 64 + 640)), (at0 a_img), (at0 (Z.of_nat msglen)), md.
  refine (conj MOK (conj _ (conj _ (conj _ (conj HS (conj Sc (conj _ (conj Lm _)))))))).
  { cbn [initial getMachine getPc]. unfold clean_pos. rewrite Zmod.of_Z_add. reflexivity. }
  { subst regs. reflexivity. }
  { subst regs. reflexivity. }
  { eexists. rewrite Hz. unfold desc, ReportClosed.at0 in L. subst a_ob a_buf a_img nk nd nn no ni. ecancel_assumption. }
  eapply runsToNonDet.runsTo_weaken.
  1: eapply (attest_clean_riscv (at0 0x100000) (at0 0x200258) (at0 0x300000) [] [] (at0 0) (at0 a_buf) (at0 a_ob) (at0 (a_ob + 192)) (at0 (a_ob + 192 + 64))
             (at0 (a_ob + 192 + 64 + 640)) (at0 44) (bits.of_Z 32 nk) (at0 (44 + nk)) (bits.of_Z 32 nd)
             (at0 (44 + nk + nd)) (bits.of_Z 32 nn) (at0 (44 + nk + nd + nn)) (at0 (44 + nk + nd + nn + 64))
             (bits.of_Z 32 no) (at0 a_img) (bits.of_Z 32 ni) E.key E.dom E.nonce hs E.out E.image pre old obuf0 out0 work0 ks0 (emp True) [] md
             (at0 0x200000) (emp True) (emp True) initial).
  - unfold desc, ReportClosed.at0 in L. subst a_ob a_buf a_img nk nd nn no ni. ecancel_assumption.
  - apply U. lia.
  - apply U. lia.
  - apply U. lia.
  - apply U. lia.
  - apply U. vm_compute. split; [discriminate|reflexivity].
  - exact Hk.
  - exact Hh.
  - exact Hpre.
  - exact Hol.
  - rewrite Hol. vm_compute. reflexivity.
  - exact Hob.
  - exact Ho0.
  - exact Hw.
  - exact Hks.
  - exact HK.
  - vm_compute. reflexivity.
  - cbn [initial getMachine getPc]. unfold clean_pos. rewrite Zmod.of_Z_add. reflexivity.
  - subst regs. reflexivity.
  - vm_compute. reflexivity.
  - subst regs. reflexivity.
  - reflexivity.
  - reflexivity.
  - exact MOK.
  - cbv beta. intros final (mH' & len & HF & HM & Hlen & HR & HP & _ & Hm).
    assert (El : len = at0 (Z.of_nat msglen))
      by (apply Zmod.unsigned_inj; rewrite Lm; exact Hlen).
    subst len.
    refine (conj HP (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
    + destruct (HR 10 ltac:(lia)) as (A & _). exact (A eq_refl).
    + destruct (HR 1 ltac:(lia)) as (_ & A & _). exact (A eq_refl).
    + destruct (HR 2 ltac:(lia)) as (_ & _ & A & _). exact (A eq_refl).
    + apply Forall_forall. intros r Hr.
      assert (E : existsb (Z.eqb r) scrubbed = true)
        by (apply existsb_exists; exists r; split; [exact Hr|apply Z.eqb_refl]).
      destruct (scrub_sound r E) as (Rr & Cr & N1 & N10). destruct (HR r Rr) as (_ & _ & _ & A & _). exact (A Cr N1 N10).
    + exists (SeparationLogic.program RV32IM (at0 0x100000) clean_instrs * emp True * emp True * eq mH')%sep.
      assert (I : Lift1Prop.iff1
        (SeparationLogic.program RV32IM (at0 0x100000) clean_instrs * arr (at0 0x200000) (repeat Byte.x00 600) *
         emp True * emp True * eq mH')%sep
        (arr (at0 0x200000) (repeat Byte.x00 600) *
         (SeparationLogic.program RV32IM (at0 0x100000) clean_instrs * emp True * emp True * eq mH'))%sep) by cancel.
      exact (proj1 (I _) HF).
    + exists mH'. eexists. split; [exact Hm|]. ecancel_assumption.
Qed.

Print Assumptions clean_riscv_non_vide.
Check clean_riscv_non_vide.

(** ---- cas fautifs : la prémisse violée est réfutée ---- *)

(* Une pile plus courte d'un mot ne satisfait pas la prémisse de taille. *)
Lemma clean_short_stack_refused (lo hi : bits 32) :
  Zmod.unsigned (Zmod.sub hi lo) = frame_bytes - 4 -> Zmod.unsigned (Zmod.sub hi lo) <> frame_bytes.
Proof. unfold frame_bytes. intros -> H. discriminate H. Qed.

(* Sans octet de code à l'adresse de chargement, [machine_ok] est faux, quels que soient pile et données. *)
Lemma clean_no_code_refused (p lo hi : bits 32) mH (Rdata Rexec : ReportClosed.mem32 -> Prop) (m : MetricRiscvMachine) :
  map.get (getMem m) p = None -> ~ LowerPipeline.machine_ok p lo hi clean_instrs mH Rdata Rexec m.
Proof.
  intros G (S & _).
  assert (N : clean_instrs <> []).
  { intros E0. assert (C : (0 <? List.length clean_instrs)%nat = true) by (vm_compute; reflexivity).
    rewrite E0 in C. discriminate C. }
  revert G S N. generalize clean_instrs as l. intros [|i l] G S N; [congruence|].
  unfold compiler.SeparationLogic.program in S. cbn [array] in S.
  unfold compiler.SeparationLogic.ptsto_instr in S.
  (* on découpe la mémoire : aucun morceau n'a d'octet en [p] *)
  repeat match goal with
    | H : sep _ _ ?mm |- _ =>
        let a := fresh "ma" in let b := fresh "mb" in let E := fresh "Sp" in
        let H1 := fresh "Ha" in let H2 := fresh "Hb" in
        destruct H as (a & b & E & H1 & H2);
        assert (map.get a p = None /\ map.get b p = None)
          by (destruct E as [E _]; rewrite E, map.get_putmany_dec in *;
              destruct (map.get b p); [ discriminate | split; [ assumption | reflexivity ] ] );
        clear E;
        repeat match goal with K : _ /\ _ |- _ => destruct K end
    end.
  match goal with
  | H : context [LittleEndianList.le_split 4 (encode i)], Z : map.get ?mm p = None |- _ =>
      unfold sepclause_of_map in H;
      match type of H with
      | _ = mm \/ _ => fail
      | _ =>
        assert (map.get mm p <> None); [|congruence];
        first [subst mm | rewrite H | rewrite <- H];
        apply (@coqutil.Map.OfListWord.map.get_of_list_word_at_domain 32 eq_refl _ _ mem32_ok);
        rewrite LittleEndianList.length_le_split, Zmod.unsigned_sub, Z.sub_diag; cbn; lia
      end
  end.
Qed.

Print Assumptions clean_short_stack_refused.
Print Assumptions clean_no_code_refused.
