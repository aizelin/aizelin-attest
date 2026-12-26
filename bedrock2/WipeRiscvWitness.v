(** Les prémisses de [attest_report_wiped_riscv] sont satisfaisables : [riscv_non_vide] exhibe un état concret
    de la machine riscv-coq (image, pile, données du témoin source) auquel le théorème s'applique ; puis deux
    cas fautifs (pile trop courte, image absente) où une prémisse est réfutée. *)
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
From AizelinHmac Require Import HmacCode HmacMain HmacClosed ReportCode ReportMain ReportClosed WipeCode WipeMain WipeClosed WipeSize WipeRiscv.
Import ListNotations.
Open Scope Z_scope. Open Scope string_scope. Open Scope list_scope.
Local Existing Instance coqutil.Map.SortedListString.map.
Local Existing Instance coqutil.Map.SortedListString.ok.
Local Existing Instance ReportClosed.mem32.
Local Existing Instance ReportClosed.mem32_ok.
Local Instance localsL32 : map.map Z (bits 32) := SortedListZ.map (bits 32).
Local Instance localsL32_ok : map.ok localsL32 := SortedListZ.ok _.
Local Instance RV32I_bitwidth : FlatToRiscvCommon.bitwidth_iset 32 RV32IM := eq_refl.

Local Notation at0 z := (bits.of_Z 32 z).
Definition img : list Init.Byte.byte := flat_map (fun i => LittleEndianList.le_split 4 (encode i)) instrs.

Lemma gow (a : bits 32) (xs : list Init.Byte.byte) i :
  map.get (map.of_list_word_at a xs : ReportClosed.mem32) i = nth_error xs (Z.to_nat (Zmod.unsigned (Zmod.sub i a))).
Proof. apply OfListWord.map.get_of_list_word_at. all: try exact _. all: reflexivity. Qed.

Lemma range (b : Z) (l : list Init.Byte.byte) (k : bits 32) v :
  map.get (map.of_list_word_at (at0 b) l : ReportClosed.mem32) k = Some v ->
  0 <= b -> b + Z.of_nat (List.length l) < 2 ^ 32 -> b <= Zmod.unsigned k < b + Z.of_nat (List.length l).
Proof.
  intros H Hb Hl. rewrite gow in H.
  assert (L : (Z.to_nat (Zmod.unsigned (Zmod.sub k (at0 b))) < List.length l)%nat)
    by (destruct (le_lt_dec (List.length l) (Z.to_nat (Zmod.unsigned (Zmod.sub k (at0 b))))) as [G|G]; [rewrite (proj2 (List.nth_error_None _ _) G) in H; discriminate|exact G]).
  pose proof (uns_range k). pose proof (uns_range (Zmod.sub k (at0 b))).
  assert (B : Zmod.unsigned (at0 b) = b) by (apply bits.unsigned_of_Z_small; lia).
  assert (S : Zmod.unsigned (Zmod.sub k (at0 b)) = (Zmod.unsigned k - b) mod 2 ^ 32)
    by (rewrite Zmod.unsigned_sub, B; reflexivity).
  rewrite S in L.
  destruct (Z_lt_ge_dec (Zmod.unsigned k) b).
  - rewrite <- (Z_mod_plus_full _ 1) in L. rewrite Z.mod_small in L by lia. lia.
  - rewrite Z.mod_small in L by lia. lia.
Qed.

Lemma all_valid : Forall (fun i => verify i RV32IM) instrs.
Proof.
  unfold instrs. repeat (apply Forall_nil || apply Forall_cons).
  all: vm_compute; repeat split; try discriminate; try reflexivity; auto.
Qed.


Local Notation bytes_of is_ := (flat_map (fun i => LittleEndianList.le_split 4 (encode i)) is_) (only parsing).

Lemma len_bytes is_ : List.length (bytes_of is_) = (4 * List.length is_)%nat.
Proof. induction is_; [reflexivity|]. cbn [flat_map]. rewrite length_app, length_le_split, IHis_. cbn [List.length]. lia. Qed.

Lemma prog_mem (is_ : list Instruction) : Forall (fun i => verify i RV32IM) is_ ->
  forall p, 0 <= p -> p mod 4 = 0 -> p + 4 * Z.of_nat (List.length is_) < 2 ^ 32 ->
  SeparationLogic.program RV32IM (at0 p) is_ (map.of_list_word_at (at0 p) (bytes_of is_) : ReportClosed.mem32).
Proof.
  induction 1 as [|i l Hv Hl IH]; intros p Hp Ha Hb.
  - unfold SeparationLogic.program. cbn [array flat_map]. unfold emp. split; [|exact I]. apply map.map_ext. intros k.
    rewrite gow, map.get_empty. destruct (Z.to_nat _); reflexivity.
  - cbn [List.length] in Hb. cbn [flat_map].
    assert (A : sep (eq (map.of_list_word_at (at0 p) (LittleEndianList.le_split 4 (encode i))))
                    (eq (map.of_list_word_at (at0 (p + 4)) (bytes_of l)))
                    (map.of_list_word_at (at0 p) (LittleEndianList.le_split 4 (encode i) ++ bytes_of l) : ReportClosed.mem32)).
    { replace (at0 (p + 4)) with (Zmod.add (at0 p) (at0 4)) by (rewrite Zmod.of_Z_add; reflexivity).
      apply (Array.sep_eq_of_list_word_at_app (at0 p) (LittleEndianList.le_split 4 (encode i)) (bytes_of l) 4).
      - rewrite length_le_split. reflexivity.
      - rewrite length_le_split, len_bytes. lia.
      - reflexivity. }
    destruct A as (m1 & m2 & Hsp & H1 & H2).
    unfold SeparationLogic.program. cbn [array]. exists m1, m2. split; [exact Hsp|]. split.
    + unfold SeparationLogic.ptsto_instr.
      apply sep_emp_r. split; [apply sep_emp_r; split|].
      * symmetry in H1. exact (eq_sym H1).
      * left. exact Hv.
      * rewrite bits.unsigned_of_Z_small by lia. exact Ha.
    + subst m2.
      replace (Zmod.add (at0 p) _) with (at0 (p + 4)) by (rewrite Zmod.of_Z_add; reflexivity).
      apply IH; [lia| |lia]. rewrite Z.add_mod, Ha by lia. reflexivity.
Qed.

Lemma dj a la b lb : 0 <= a -> a + Z.of_nat (List.length la) <= b -> b + Z.of_nat (List.length lb) < 2 ^ 32 ->
  map.disjoint (map.of_list_word_at (at0 a) la : ReportClosed.mem32) (map.of_list_word_at (at0 b) lb).
Proof.
  intros Ha Hab Hb k v1 v2 H1 H2. apply range in H1; [|lia|lia]. apply range in H2; lia.
Qed.

Lemma avail (l : list Init.Byte.byte) : Z.of_nat (List.length l) = 512 ->
  LowerPipeline.mem_available (at0 0x200000) (at0 0x200200) (map.of_list_word_at (at0 0x200000) l : ReportClosed.mem32).
Proof.
  intros Hl. unfold LowerPipeline.mem_available. exists l. apply sep_emp_l. split.
  - rewrite Hl. reflexivity.
  - unfold LowerPipeline.ptsto_bytes. eapply (proj2 (Array.array1_iff_eq_of_list_word_at (at0 0x200000) l _ _)). reflexivity.
  Unshelve. rewrite Hl. discriminate.
Qed.

Module E := Attest.Instance.Exemple.
Local Notation arr := (array ptsto (bits.of_Z 32 1)).

(* Longueur du message signé par l'exemple. *)
Local Notation msglen := (List.length (EN.message E.dom E.nonce (EN.SHA512 E.image) E.out)).

(* Au départ : machine conforme (code chargé, pile, [sp] en haut), appel en cours, zones de travail non nulles.
   À l'arrivée : retour, mêmes conditions machine sur la mémoire [mH'] de [final], zones de travail nulles, tag. *)
Theorem riscv_non_vide : exists (initial : MetricRiscvMachine) (d buf ob out kp ws : bits 32) (mH : ReportClosed.mem32),
  LowerPipeline.machine_ok (at0 0x100000) (at0 0x200000) (at0 0x200200) instrs mH (emp True) (emp True) initial /\
  getPc initial = at0 (0x100000 + wiped_pos) /\
  map.get (getRegs initial) RegisterNames.ra = Some (at0 0x300000) /\
  LowerPipeline.arg_regs_contain (getRegs initial) [d; buf; ob; out; kp; ws] /\
  (exists R, (arr buf (repeat Byte.xaa (128 + msglen)) * arr ob obuf0 * arr ws work0 * arr out out0 * R)%sep mH) /\
  FlatToRiscvCommon.runsTo initial (fun final : MetricRiscvMachine =>
    getPc final = at0 0x300000 /\
    exists mH' R',
      LowerPipeline.machine_ok (at0 0x100000) (at0 0x200000) (at0 0x200200) instrs mH' (emp True) (emp True) final /\
      (arr buf (zeros (128 + msglen)) * arr ob (zeros 192) * arr ws (zeros 1024) *
       arr out (EN.HMAC E.key (EN.message E.dom E.nonce (EN.SHA512 E.image) E.out)) * R')%sep mH').
Proof.
  set (hs := EN.SHA512 E.image).
  set (pre := repeat Byte.xaa 128).
  set (old := repeat Byte.xaa (96 + List.length E.dom + List.length E.nonce + List.length E.out)).
  assert (Hh : List.length hs = 64%nat) by apply EN.SHA512_length.
  assert (Hpre : List.length pre = 128%nat) by apply repeat_length.
  assert (Hol : List.length old = (96 + List.length E.dom + List.length E.nonce + List.length E.out)%nat)
    by apply repeat_length.
  assert (Hbig : Z.of_nat (List.length E.key) + Z.of_nat (List.length E.dom) + Z.of_nat (List.length E.nonce) +
                 Z.of_nat (List.length E.out) < 2 ^ 30) by (vm_compute; reflexivity).
  assert (Hks : List.length ks0 = 80%nat) by (vm_compute; reflexivity).
  assert (HK : vals ks0 = AizelinSB.Sha512.K) by (vm_compute; reflexivity).
  assert (Hk : (List.length E.key <= 128)%nat) by (apply Nat.leb_le; vm_compute; reflexivity).
  assert (Hob : List.length obuf0 = 192%nat) by reflexivity.
  assert (Ho0 : List.length out0 = 64%nat) by reflexivity.
  assert (Hw : List.length work0 = 1024%nat) by reflexivity.
  pose proof (run_layout E.key E.dom E.nonce hs E.out pre old obuf0 out0 work0 ks0 Hh Hbig Hpre Hol Hob Ho0 Hw Hks)
    as L.
  set (nk := Z.of_nat (List.length E.key)). set (nd := Z.of_nat (List.length E.dom)).
  set (nn := Z.of_nat (List.length E.nonce)). set (no := Z.of_nat (List.length E.out)).
  set (a_buf := 36 + nk + nd + nn + 64 + no).
  set (a_ob := a_buf + (128 + (96 + nd + nn + no))).
  set (md := memr E.key E.dom E.nonce hs E.out pre old obuf0 out0 work0 ks0) in *.
  assert (Md : exists c, md = map.of_list_word_at (at0 0) c /\ Z.of_nat (List.length c) < 0x20000).
  { eexists. split; [subst md; unfold memr; reflexivity|]. vm_compute. reflexivity. }
  destruct Md as (c & Emd & Lc).
  assert (Li : Z.of_nat (List.length (bytes_of instrs)) = 6520) by (vm_compute; reflexivity).
  idtac "M1".
  set (mi := map.of_list_word_at (at0 0x100000) (bytes_of instrs) : ReportClosed.mem32).
  set (stk := repeat Byte.x00 512).
  assert (Ls : Z.of_nat (List.length stk) = 512) by (vm_compute; reflexivity).
  set (ms := map.of_list_word_at (at0 0x200000) stk : ReportClosed.mem32).
  assert (Ems : ms = map.of_list_word_at (at0 0x200000) stk) by reflexivity.
  idtac "M2".
  assert (D1 : map.disjoint mi ms) by (apply dj; rewrite ?Li, ?Ls; lia).
  assert (D2 : map.disjoint md mi) by (rewrite Emd; apply dj; rewrite ?Li; lia).
  assert (D3 : map.disjoint md ms) by (rewrite Emd; apply dj; rewrite ?Ls; lia).
  set (m := map.putmany (map.putmany mi ms) md).
  set (xa := List.map (fun n => at0 (0x100000 + Z.of_nat n)) (seq 0 6520)).
  set (args := [at0 0; at0 a_buf; at0 a_ob; at0 (a_ob + 192); at0 (a_ob + 192 + 64); at0 (a_ob + 192 + 64 + 640)]).
  set (rv := fun i : Z => if Z.eqb i 1 then at0 0x300000 else if Z.eqb i 2 then at0 0x200200
                          else if andb (Z.leb 10 i) (Z.ltb i 16) then nth (Z.to_nat (i - 10)) args (at0 0) else at0 0).
  set (regs := map.of_list (List.map (fun n => (Z.of_nat n, rv (Z.of_nat n))) (seq 1 31)) : localsL32).
  idtac "M3".
  set (initial := mkMetricRiscvMachine
         (mkRiscvMachine regs (at0 (0x100000 + 5772)) (at0 (0x100000 + 5776)) m xa [] (Some [])) Platform.MetricLogging.EmptyMetricLog).
  idtac "M4".
  assert (Pm : SeparationLogic.program RV32IM (at0 0x100000) instrs mi).
  { apply prog_mem; [exact all_valid|lia|reflexivity|]. vm_compute. reflexivity. }
  idtac "M5".
  assert (Av : LowerPipeline.mem_available (at0 0x200000) (at0 0x200200) ms).
  { rewrite Ems. apply avail. exact Ls. }
  idtac "M6".
  assert (Eimg : mi = map.of_list_word_at (at0 0x100000) (bytes_of instrs)) by reflexivity.
  assert (Ems0 : ms = map.of_list_word_at (at0 0x200000) stk) by exact Ems.
  clearbody mi ms md stk.
  assert (MOK : LowerPipeline.machine_ok (at0 0x100000) (at0 0x200000) (at0 0x200200) instrs md (emp True) (emp True) initial).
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
      assert (Q : (SeparationLogic.program RV32IM (at0 0x100000) instrs * emp True)%sep mi)
        by (apply sep_emp_r; split; [exact Pm|exact I]).
      destruct (Hx mi Q) as (v & Gv). rewrite Eimg in Gv. apply range in Gv; [|lia|rewrite Li; vm_compute; reflexivity].
      unfold xa. change (In x (List.map (fun n => at0 (0x100000 + Z.of_nat n)) (seq 0 6520))).
      apply in_map_iff. exists (Z.to_nat (Zmod.unsigned x - 0x100000)). split.
      + rewrite Z2Nat.id by lia. replace (0x100000 + (Zmod.unsigned x - 0x100000)) with (Zmod.unsigned x) by lia.
        apply Zmod.of_Z_unsigned.
      + rewrite Li in Gv. apply in_seq. change 6520%nat with (Z.to_nat 6520). lia.
    - reflexivity.
    - reflexivity.
    - idtac "M9". intros r Hr. cbn [initial getMachine getRegs].
      assert (C : In r (List.map Z.of_nat (seq 1 31))).
      { apply in_map_iff. exists (Z.to_nat r). split; [lia|apply in_seq; lia]. }
      cbn [seq List.map] in C.
      repeat (destruct C as [<-|C]; [eexists; subst regs; reflexivity|]). destruct C.
    - reflexivity.
    - idtac "M10". assert (Xa : forall a, In a xa -> 0x100000 <= Zmod.unsigned a < 0x100000 + 6520).
      { intros a Ha. unfold xa in Ha. apply in_map_iff in Ha. destruct Ha as (n & <- & Hn). apply in_seq in Hn.
        assert (Z.of_nat n < 6520) by (change 6520%nat with (Z.to_nat 6520) in Hn; lia).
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
      + intros a. destruct (Z_le_dec 0x100000 (Zmod.unsigned a)); [destruct (Z_lt_dec (Zmod.unsigned a) 0x101978)|].
        * right. intros B. apply Safe in B. lia.
        * left. intros A. apply Xa in A. lia.
        * left. intros A. apply Xa in A. lia. }
  idtac "M11".
  destruct (attest_report_wiped_riscv (at0 0x100000) (at0 0x200200) (at0 0x300000) [] []) as (ft & H).
  assert (Hz : repeat Byte.xaa (128 + msglen) = pre ++ old) by (vm_compute; reflexivity). fold hs in Hz.
  exists initial, (at0 0), (at0 a_buf), (at0 a_ob), (at0 (a_ob + 192)), (at0 (a_ob + 192 + 64)),
    (at0 (a_ob + 192 + 64 + 640)), md.
  refine (conj MOK (conj _ (conj _ (conj _ (conj _ _))))).
  { cbn [initial getMachine getPc]. unfold wiped_pos. rewrite Zmod.of_Z_add. reflexivity. }
  { subst regs. reflexivity. }
  { subst regs. reflexivity. }
  { eexists. rewrite Hz. unfold desc, ReportClosed.at0 in L. subst a_ob a_buf nk nd nn no. ecancel_assumption. }
  assert (U : forall z, 0 <= z < 2 ^ 32 -> Zmod.unsigned (bits.of_Z 32 z) = z)
    by (intros; apply bits.unsigned_of_Z_small; assumption).
  idtac "M12".
  eapply runsToNonDet.runsTo_weaken.
  1: eapply (H (at0 0) (at0 a_buf) (at0 a_ob) (at0 (a_ob + 192)) (at0 (a_ob + 192 + 64))
             (at0 (a_ob + 192 + 64 + 640)) (at0 36) (bits.of_Z 32 nk) (at0 (36 + nk)) (bits.of_Z 32 nd)
             (at0 (36 + nk + nd)) (bits.of_Z 32 nn) (at0 (36 + nk + nd + nn)) (at0 (36 + nk + nd + nn + 64))
             (bits.of_Z 32 no) E.key E.dom E.nonce hs E.out pre old obuf0 out0 work0 ks0 (emp True) [] md
             (at0 0x200000) (emp True) (emp True) initial).
  - idtac "M13". unfold desc, ReportClosed.at0 in L. subst a_ob a_buf nk nd nn no. ecancel_assumption.
  - apply U. lia.
  - apply U. lia.
  - apply U. lia.
  - apply U. lia.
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
  - vm_compute. discriminate.
  - vm_compute. reflexivity.
  - cbn [initial getMachine getPc]. rewrite Zmod.of_Z_add. reflexivity.
  - subst regs. reflexivity.
  - vm_compute. reflexivity.
  - subst regs. reflexivity.
  - reflexivity.
  - reflexivity.
  - idtac "M14". exact MOK.
  - idtac "M15". cbv beta. intros final (mH' & len & kH' & _ & HM & _ & _ & _ & _ & HP & Hm).
    split; [exact HP|]. exists mH'. eexists. split; [exact Hm|]. ecancel_assumption.
Qed.

Print Assumptions riscv_non_vide.
Check riscv_non_vide.

(** ---- cas fautifs : la prémisse violée est réfutée ---- *)

(* Une pile plus courte d'un mot ne satisfait pas la prémisse de taille. *)
Lemma short_stack_refused (lo hi : bits 32) :
  Zmod.unsigned (Zmod.sub hi lo) = 4 * (stack_words - 1) ->
  ~ stack_words <= Zmod.unsigned (Zmod.sub hi lo) / SeparationLogic.bytes_per_word (width:=32).
Proof. intros -> H. apply Z.leb_le in H. vm_compute in H. discriminate H. Qed.

(* Sans octet de code à l'adresse de chargement, [machine_ok] est faux, quels que soient pile et données. *)
Lemma no_code_refused (p lo hi : bits 32) mH (Rdata Rexec : ReportClosed.mem32 -> Prop) (m : MetricRiscvMachine) :
  map.get (getMem m) p = None -> ~ LowerPipeline.machine_ok p lo hi instrs mH Rdata Rexec m.
Proof.
  intros G (S & _).
  assert (N : instrs <> []).
  { intros E0. assert (C : (0 <? List.length instrs)%nat = true) by (vm_compute; reflexivity).
    rewrite E0 in C. discriminate C. }
  revert G S N. generalize instrs as l. intros [|i l] G S N; [congruence|].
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

Print Assumptions short_stack_refused.
Print Assumptions no_code_refused.
