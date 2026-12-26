(** Les prémisses d'[attest_any_key_clean_riscv] sont satisfaisables avec une clé de 131 octets. [temoin Rdata Rexec] :
    un état concret de la machine riscv-coq (image et enveloppe, clé et descripteur, pile de [any_frame_bytes] octets
    non nulle, registres de travail non nuls, trace [Some []]) auquel le théorème s'applique.
    [any_clean_riscv_non_vide] : cadres vides. [any_clean_riscv_cadre_non_vide] : 64 octets de données de l'appelant
    ([Rdata]) et une boucle [jal 0, 0] à l'adresse de retour ([Rexec]), conservés à l'arrivée. Limites : le cadre [R]
    du théorème reste vide ; l'exécution de la boucle n'est pas montrée. Puis deux cas fautifs (pile plus courte d'un
    mot, code absent). *)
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
From AizelinHmac Require Import HmacCode HmacMain HmacClosed ReportCode ReportMain ReportClosed MeasureCode MeasureMain MeasureClosed WipeCode WipeMain WipeRiscvWitness FullCode FullMain FullClosed FullRiscvWitness AnyKeyCode AnyKeyMain AnyKeyClosed AnyKeySize AnyKeyRiscv AnyKeyRiscvWitness CleanCode CleanRiscv AnyCleanCode AnyCleanRiscv.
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

Lemma all_valid_any_clean : Forall (fun i => verify i RV32IM) any_clean_instrs.
Proof.
  unfold any_clean_instrs. apply Forall_app. split; [exact all_valid|].
  apply Forall_forall. intros i Hi.
  assert (A : Forall (fun i => verify i RV32IM) any_wrapper).
  { unfold any_wrapper, any_wrap_call, any_wrap_stack, wrap_regs, wrap_ret, scrubbed. cbn [seq List.map app].
    repeat (apply Forall_nil || apply Forall_cons).
    all: vm_compute; repeat split; try discriminate; try reflexivity; auto. }
  exact (proj1 (Forall_forall _ _) A i Hi).
Qed.

Lemma avail_any_clean (l : list Init.Byte.byte) : Z.of_nat (List.length l) = 684 ->
  LowerPipeline.mem_available (at0 0x200000) (at0 0x2002AC) (map.of_list_word_at (at0 0x200000) l : ReportClosed.mem32).
Proof.
  intros Hl. unfold LowerPipeline.mem_available. exists l. apply sep_emp_l. split.
  - rewrite Hl. reflexivity.
  - unfold LowerPipeline.ptsto_bytes. eapply (proj2 (Array.array1_iff_eq_of_list_word_at (at0 0x200000) l _ _)). reflexivity.
  Unshelve. rewrite Hl. discriminate.
Qed.

(* Mêmes octets que [CleanRiscv.bytes_at], sans sa borne de 600 octets : la pile en fait 684. *)
Lemma bytes_at_large (a : bits 32) (l : list Init.Byte.byte) : Z.of_nat (List.length l) <= 2 ^ 32 ->
  Lift1Prop.iff1 (arr a l) (eq (map.of_list_word_at a l) : ReportClosed.mem32 -> Prop).
Proof.
  intros H. apply Array.array1_iff_eq_of_list_word_at; try discriminate; [exact ReportClosed.mem32_ok|exact H].
Qed.

(* [run_layout] suivi de la zone [hk], pour des contenus quelconques : sur les octets concrets, l'unification de
   [mem_ext] déplie toute la mémoire et prend des minutes. *)
Lemma layout_ext (kb dm nc h0 ot img pre old obuf o0 work : list Init.Byte.byte) (ks : list (bits 32 * bits 32))
    (x : list Init.Byte.byte) :
  let nk := Z.of_nat (List.length kb) in let nd := Z.of_nat (List.length dm) in
  let nn := Z.of_nat (List.length nc) in let no := Z.of_nat (List.length ot) in
  let ni := Z.of_nat (List.length img) in
  let c := MeasureClosed.content kb dm nc h0 ot img pre old obuf o0 work ks in
  List.length h0 = 64%nat -> nk + nd + nn + no + ni < 2 ^ 30 -> List.length pre = 128%nat ->
  List.length old = (96 + List.length dm + List.length nc + List.length ot)%nat ->
  List.length obuf = 192%nat -> List.length o0 = 64%nat -> List.length work = 1024%nat -> List.length ks = 80%nat ->
  Z.of_nat (List.length (c ++ x)) <= 2 ^ 32 ->
  ((array scalar (at0 4) (at0 0) (MeasureClosed.desc kb dm nc ot img) * arr (at0 44) kb * arr (at0 (44 + nk)) dm *
     arr (at0 (44 + nk + nd)) nc * arr (at0 (44 + nk + nd + nn)) h0 * arr (at0 (44 + nk + nd + nn + 64)) ot *
     arr (at0 (44 + nk + nd + nn + 64 + no)) img * arr (at0 (44 + nk + nd + nn + 64 + no + ni)) (pre ++ old) *
     arr (at0 (44 + nk + nd + nn + 64 + no + ni + (128 + (96 + nd + nn + no)))) obuf *
     arr (at0 (44 + nk + nd + nn + 64 + no + ni + (128 + (96 + nd + nn + no)) + 192)) o0 *
     parr (at0 (44 + nk + nd + nn + 64 + no + ni + (128 + (96 + nd + nn + no)) + 192 + 64)) ks *
     arr (at0 (44 + nk + nd + nn + 64 + no + ni + (128 + (96 + nd + nn + no)) + 192 + 64 + 640)) work * emp True)%sep * arr (at0 (Z.of_nat (List.length c))) x)%sep (map.of_list_word_at (at0 0) (c ++ x) : ReportClosed.mem32).
Proof.
  intros nk nd nn no ni c Hh Hbig Hpre Hol Hob Ho0 Hw Hks Hl.
  exact (mem_ext c x _ Hl (MeasureClosed.run_layout kb dm nc h0 ot img pre old obuf o0 work ks Hh Hbig Hpre Hol Hob Ho0 Hw Hks)).
Qed.

Local Notation rmem := ReportClosed.mem32.

(* L'état [st] auquel on ajoute la mémoire [mf] et les adresses exécutables [xf]. *)
Definition with_frame (st : MetricRiscvMachine) (mf : rmem) (xf : list (bits 32)) : MetricRiscvMachine :=
  mkMetricRiscvMachine
    (mkRiscvMachine (getRegs st) (getPc st) (getNextPc st) (map.putmany (getMem st) mf) (xf ++ getXAddrs st)
       (getLog st) (getTrace st)) (getMetrics st).

Lemma bits_dec (a b : bits 32) : {a = b} + {a <> b}.
Proof.
  destruct (Z.eq_dec (Zmod.unsigned a) (Zmod.unsigned b)) as [E|E]; [left; apply Zmod.unsigned_inj; exact E|right; congruence].
Qed.

(* Un état conforme au cadre vide reste conforme quand on lui ajoute des données [mrd] et du code [mrx] disjoints. *)
Lemma machine_ok_frame p lo hi (is_ : list Instruction) mH (Rd Rx : rmem -> Prop) (st : MetricRiscvMachine)
    (mi mrd mrx : rmem) (xf : list (bits 32)) :
  LowerPipeline.machine_ok p lo hi is_ mH (emp True) (emp True) st ->
  SeparationLogic.program RV32IM p is_ mi -> (forall a v, map.get mi a = Some v -> In a (getXAddrs st)) ->
  Rd mrd -> Rx mrx -> (forall a v, map.get mrx a = Some v -> In a xf) ->
  map.disjoint mi mrx -> map.disjoint mrd mrx -> map.disjoint (getMem st) (map.putmany mrd mrx) ->
  (forall a : bits 32, MinimalMMIO.isMMIOAddr a -> map.get mrd a = None /\ map.get mrx a = None /\ ~ In a xf) ->
  LowerPipeline.machine_ok p lo hi is_ mH Rd Rx (with_frame st (map.putmany mrd mrx) xf).
Proof.
  intros (HM & _ & Hal & Hn & Hr & Hsp & Hv) Pi Xi Hd Hx Xx D1 D2 D3 Hio.
  unfold LowerPipeline.machine_ok, with_frame. cbn [getMachine getMem getXAddrs getPc getNextPc getRegs].
  refine (conj _ (conj _ (conj Hal (conj Hn (conj Hr (conj Hsp _)))))).
  - rewrite !(iff1ToEq (sep_emp_True_r _)) in HM.
    assert (Q : ((SeparationLogic.program RV32IM p is_ * LowerPipeline.mem_available lo hi * eq mH) *
                 (Rd * Rx))%sep (map.putmany (getMem st) (map.putmany mrd mrx))).
    { exists (getMem st), (map.putmany mrd mrx). split; [split; [reflexivity|exact D3]|]. split; [exact HM|].
      exists mrd, mrx. split; [split; [reflexivity|exact D2]|]. split; assumption. }
    ecancel_assumption.
  - intros a Ha.
    assert (Q : (SeparationLogic.program RV32IM p is_ * Rx)%sep (map.putmany mi mrx)).
    { exists mi, mrx. split; [split; [reflexivity|exact D1]|]. split; assumption. }
    destruct (Ha _ Q) as (v & G). rewrite map.get_putmany_dec in G.
    change (In a (xf ++ getXAddrs st)). apply in_or_app.
    destruct (map.get mrx a) eqn:E; [left; exact (Xx _ _ E)|right; exact (Xi _ _ G)].
  - destruct Hv as (U & V). split; cbn [getMachine getMem getXAddrs].
    + cbv [map.undef_on map.agree_on] in *. intros a Ha. specialize (U a Ha). rewrite map.get_empty in *.
      destruct (Hio a Ha) as (N1 & N2 & _). rewrite !map.get_putmany_dec, N1, N2. exact U.
    + intros a. destruct (V a) as [A|A]; [|right; exact A].
      destruct (in_dec bits_dec a xf) as [I|I].
      * right. intros B. exact (proj2 (proj2 (Hio a B)) I).
      * left. intros C. apply in_app_or in C. destruct C as [C|C]; [exact (I C)|exact (A C)].
Qed.

(* Au départ : image et enveloppe chargées, clé de 131 octets désignée par le descripteur [d], journal vide, pile de
   [any_frame_bytes] octets à 0xaa, registres de travail non nuls, appel en cours. À l'arrivée : retour, résultat dans
   [a0], pile et registres de travail à zéro, tag, mêmes cadres. *)
Definition temoin (Rd Rx : rmem -> Prop) : Prop := exists (initial : MetricRiscvMachine) (d buf ob out kp ws hk ai len : bits 32)
    (mH : ReportClosed.mem32),
  LowerPipeline.machine_ok (at0 0x100000) (at0 0x200000) (at0 0x2002AC) any_clean_instrs mH Rd Rx initial /\
  getPc initial = at0 (0x100000 + any_clean_pos) /\
  getLog initial = [] /\ getTrace initial = Some [] /\
  map.get (getRegs initial) RegisterNames.ra = Some (at0 0x300000) /\
  LowerPipeline.arg_regs_contain (getRegs initial) [d; buf; ob; out; kp; ws; hk] /\
  (exists R, (arr (at0 0x200000) (repeat Byte.xaa 684) * R)%sep (getMem initial)) /\
  Forall (fun r => exists v, map.get (getRegs initial) r = Some v /\ v <> at0 0) scrubbed /\
  (exists R, (array scalar (at0 4) d (MeasureClosed.desc key131 E.dom E.nonce E.out E.image) * arr (at0 44) key131 *
              arr buf (repeat Byte.xaa (128 + msglen)) * arr ob obuf0 * arr ws work0 * arr ai E.image *
              arr out out0 * arr hk (repeat Byte.xaa 64) * R)%sep mH) /\
  Zmod.unsigned len = Z.of_nat msglen /\
  FlatToRiscvCommon.runsTo initial (fun final : MetricRiscvMachine =>
    getPc final = at0 0x300000 /\
    map.get (getRegs final) 10 = Some len /\
    map.get (getRegs final) 1 = Some (at0 0x300000) /\
    map.get (getRegs final) 2 = Some (at0 0x2002AC) /\
    Forall (fun r => map.get (getRegs final) r = Some (at0 0)) scrubbed /\
    (exists R, (arr (at0 0x200000) (repeat Byte.x00 684) * R)%sep (getMem final)) /\
    exists mH' R',
      LowerPipeline.machine_ok (at0 0x100000) (at0 0x200000) (at0 0x2002AC) any_clean_instrs mH' Rd Rx final /\
      (arr buf (zeros (128 + msglen)) * arr ob (zeros 192) * arr ws (zeros 1024) * arr hk (zeros 64) * arr ai E.image *
       arr out (EN.HMAC key131 (EN.message E.dom E.nonce (EN.SHA512 E.image) E.out)) * R')%sep mH').

(* Le cadre : données [mrd] et code [mrx], disjoints, entre 0x300000 et le premier périphérique. *)
Lemma temoin_cadre (Rd Rx : rmem -> Prop) (mrd mrx : rmem) (xf : list (bits 32)) :
  Rd mrd -> Rx mrx -> (forall a v, map.get mrx a = Some v -> In a xf) ->
  (forall a v, map.get mrd a = Some v -> 0x300000 <= Zmod.unsigned a < 0x10000000) ->
  (forall a, In a xf -> 0x300000 <= Zmod.unsigned a < 0x10000000) ->
  map.disjoint mrd mrx -> temoin Rd Rx.
Proof.
  intros Pd Px Dx Lf Lx Dd. unfold temoin.
  set (hk0 := repeat Byte.xaa 64).
  set (hs := repeat Byte.xaa 64).
  set (pre := repeat Byte.xaa 128).
  set (old := repeat Byte.xaa (96 + List.length E.dom + List.length E.nonce + List.length E.out)).
  assert (Hh : List.length hs = 64%nat) by apply repeat_length.
  assert (Hpre : List.length pre = 128%nat) by apply repeat_length.
  assert (Hol : List.length old = (96 + List.length E.dom + List.length E.nonce + List.length E.out)%nat)
    by apply repeat_length.
  assert (Hhk : List.length hk0 = 64%nat) by apply repeat_length.
  assert (Hbig : Z.of_nat (List.length key131) + Z.of_nat (List.length E.dom) + Z.of_nat (List.length E.nonce) +
                 Z.of_nat (List.length E.out) + Z.of_nat (List.length E.image) < 2 ^ 30) by (vm_compute; reflexivity).
  assert (Hks : List.length ks0 = 80%nat) by (vm_compute; reflexivity).
  assert (HK : vals ks0 = AizelinSB.Sha512.K) by (vm_compute; reflexivity).
  assert (Hob : List.length obuf0 = 192%nat) by reflexivity.
  assert (Ho0 : List.length out0 = 64%nat) by reflexivity.
  assert (Hw : List.length work0 = 1024%nat) by reflexivity.
  set (nk := Z.of_nat (List.length key131)). set (nd := Z.of_nat (List.length E.dom)).
  set (nn := Z.of_nat (List.length E.nonce)). set (no := Z.of_nat (List.length E.out)).
  set (ni := Z.of_nat (List.length E.image)).
  set (a_img := 44 + nk + nd + nn + 64 + no).
  set (a_buf := a_img + ni).
  set (a_ob := a_buf + (128 + (96 + nd + nn + no))).
  set (cont := content key131 E.dom E.nonce hs E.out E.image pre old obuf0 out0 work0 ks0).
  assert (Lc0 : Z.of_nat (List.length (cont ++ hk0)) < 0x20000) by (vm_compute; reflexivity).
  assert (Hm : Z.of_nat (List.length (cont ++ hk0)) <= 2 ^ 32) by (vm_compute; discriminate).
  pose proof (layout_ext key131 E.dom E.nonce hs E.out E.image pre old obuf0 out0 work0 ks0 hk0 Hh Hbig Hpre Hol Hob Ho0
    Hw Hks Hm) as L'. cbv zeta in L'. fold cont in L'. clear Hm.
  unfold ReportClosed.at0 in L'.
  set (ahk := at0 (Z.of_nat (List.length cont))) in *.
  set (md := map.of_list_word_at (at0 0) (cont ++ hk0) : ReportClosed.mem32) in *.
  assert (Md : exists c, md = map.of_list_word_at (at0 0) c /\ Z.of_nat (List.length c) < 0x20000).
  { eexists. split; [subst md; reflexivity|]. exact Lc0. }
  destruct Md as (c & Emd & Lc).
  (* [cont] opaque : sa valeur n'est plus utile, et toute tactique qui la déplie prend des minutes. *)
  assert (Hahk : ahk <> at0 0)
    by (intros E0; apply (f_equal Zmod.unsigned) in E0; vm_compute in E0; discriminate E0).
  clearbody cont.
  assert (Li : Z.of_nat (List.length (bytes_of any_clean_instrs)) = 7964) by (vm_compute; reflexivity).
  set (mi := map.of_list_word_at (at0 0x100000) (bytes_of any_clean_instrs) : ReportClosed.mem32).
  set (stk := repeat Byte.xaa 684).
  assert (Ls : Z.of_nat (List.length stk) = 684) by (vm_compute; reflexivity).
  set (ms := map.of_list_word_at (at0 0x200000) stk : ReportClosed.mem32).
  assert (Ems : ms = map.of_list_word_at (at0 0x200000) stk) by reflexivity.
  assert (D1 : map.disjoint mi ms) by (apply dj; rewrite ?Li, ?Ls; lia).
  assert (D2 : map.disjoint md mi) by (rewrite Emd; apply dj; rewrite ?Li; lia).
  assert (D3 : map.disjoint md ms) by (rewrite Emd; apply dj; rewrite ?Ls; lia).
  set (m := map.putmany (map.putmany mi ms) md).
  set (xa := List.map (fun n => at0 (0x100000 + Z.of_nat n)) (seq 0 7964)).
  set (args := [at0 0; at0 a_buf; at0 a_ob; at0 (a_ob + 192); at0 (a_ob + 192 + 64); at0 (a_ob + 192 + 64 + 640); ahk]).
  set (rv := fun i : Z => if Z.eqb i 1 then at0 0x300000 else if Z.eqb i 2 then at0 0x2002AC
                          else if andb (Z.leb 10 i) (Z.ltb i 17) then nth (Z.to_nat (i - 10)) args (at0 0) else at0 0x55555555).
  set (regs := map.of_list (List.map (fun n => (Z.of_nat n, rv (Z.of_nat n))) (seq 1 31)) : localsL32).
  set (initial := mkMetricRiscvMachine
         (mkRiscvMachine regs (at0 (0x100000 + 7200)) (at0 (0x100000 + 7204)) m xa [] (Some [])) Platform.MetricLogging.EmptyMetricLog).
  assert (Pm : SeparationLogic.program RV32IM (at0 0x100000) any_clean_instrs mi).
  { apply prog_mem; [exact all_valid_any_clean|lia|reflexivity|]. vm_compute. reflexivity. }
  assert (Av : LowerPipeline.mem_available (at0 0x200000) (at0 0x2002AC) ms).
  { rewrite Ems. apply avail_any_clean. exact Ls. }
  assert (Eimg : mi = map.of_list_word_at (at0 0x100000) (bytes_of any_clean_instrs)) by reflexivity.
  assert (Ems0 : ms = map.of_list_word_at (at0 0x200000) stk) by exact Ems.
  clearbody mi ms md stk.
  assert (MOK : LowerPipeline.machine_ok (at0 0x100000) (at0 0x200000) (at0 0x2002AC) any_clean_instrs md (emp True) (emp True) initial).
  { unfold LowerPipeline.machine_ok. refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).  
    - cbn [initial getMachine getMem].
      exists (map.putmany mi ms), md. refine (conj _ (conj _ eq_refl)).
      + split; [reflexivity|]. intros k v1 v2 H1 H2.
        rewrite map.get_putmany_dec in H1. destruct (map.get ms k) eqn:Es.
        * exact (D3 k _ _ H2 Es).
        * exact (D2 k _ _ H2 H1).
      + apply sep_emp_r. split; [|exact I]. apply sep_emp_r. split; [|exact I].
        exists mi, ms. split; [split; [reflexivity|exact D1]|]. split; assumption.
    - intros x Hx. cbn [initial getMachine getXAddrs].
      assert (Q : (SeparationLogic.program RV32IM (at0 0x100000) any_clean_instrs * emp True)%sep mi)
        by (apply sep_emp_r; split; [exact Pm|exact I]).
      destruct (Hx mi Q) as (v & Gv). rewrite Eimg in Gv. apply range in Gv; [|lia|rewrite Li; vm_compute; reflexivity].
      unfold xa. change (In x (List.map (fun n => at0 (0x100000 + Z.of_nat n)) (seq 0 7964))).
      apply in_map_iff. exists (Z.to_nat (Zmod.unsigned x - 0x100000)). split.
      + rewrite Z2Nat.id by lia. replace (0x100000 + (Zmod.unsigned x - 0x100000)) with (Zmod.unsigned x) by lia.
        apply Zmod.of_Z_unsigned.
      + rewrite Li in Gv. apply in_seq. change 7964%nat with (Z.to_nat 7964). lia.
    - reflexivity.
    - reflexivity.
    - intros r Hr. cbn [initial getMachine getRegs].
      assert (C : In r (List.map Z.of_nat (seq 1 31))).
      { apply in_map_iff. exists (Z.to_nat r). split; [lia|apply in_seq; lia]. }
      cbn [seq List.map] in C.
      repeat (destruct C as [<-|C]; [eexists; subst regs; reflexivity|]). destruct C.
    - reflexivity.
    - assert (Xa : forall a, In a xa -> 0x100000 <= Zmod.unsigned a < 0x100000 + 7964).
      { intros a Ha. unfold xa in Ha. apply in_map_iff in Ha. destruct Ha as (n & <- & Hn). apply in_seq in Hn.
        assert (Z.of_nat n < 7964) by (change 7964%nat with (Z.to_nat 7964) in Hn; lia).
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
      + intros a. destruct (Z_le_dec 0x100000 (Zmod.unsigned a)); [destruct (Z_lt_dec (Zmod.unsigned a) 0x101F1C)|].
        * right. intros B. apply Safe in B. lia.
        * left. intros A. apply Xa in A. lia.
        * left. intros A. apply Xa in A. lia. }
  assert (Xi : forall a v, map.get mi a = Some v -> In a xa).
  { intros a v G. rewrite Eimg in G. apply range in G; [|lia|rewrite Li; vm_compute; reflexivity].
    unfold xa. apply in_map_iff. exists (Z.to_nat (Zmod.unsigned a - 0x100000)). split.
    - rewrite Z2Nat.id by lia. replace (0x100000 + (Zmod.unsigned a - 0x100000)) with (Zmod.unsigned a) by lia.
      apply Zmod.of_Z_unsigned.
    - rewrite Li in G. apply in_seq. change 7964%nat with (Z.to_nat 7964). lia. }
  assert (Bm : forall a v, map.get m a = Some v -> Zmod.unsigned a < 0x300000).
  { intros a v G. unfold m in G. rewrite map.get_putmany_dec in G. destruct (map.get md a) eqn:Gd.
    - rewrite Emd in Gd. apply range in Gd; lia.
    - rewrite map.get_putmany_dec in G. destruct (map.get ms a) eqn:Gs.
      + rewrite Ems0 in Gs. apply range in Gs; lia.
      + rewrite Eimg in G. apply range in G; lia. }
  assert (Bi : forall a v, map.get mi a = Some v -> Zmod.unsigned a < 0x300000).
  { intros a v G. rewrite Eimg in G. apply range in G; lia. }
  assert (Lf' : forall a v, map.get mrx a = Some v -> 0x300000 <= Zmod.unsigned a < 0x10000000) by (intros a v G; exact (Lx a (Dx a v G))).
  assert (D4 : map.disjoint m (map.putmany mrd mrx)).
  { intros a v1 v2 G1 G2. apply Bm in G1. rewrite map.get_putmany_dec in G2.
    destruct (map.get mrx a) eqn:E; [apply Lf' in E; lia|apply Lf in G2; lia]. }
  set (st' := with_frame initial (map.putmany mrd mrx) xf).
  assert (MOK' : LowerPipeline.machine_ok (at0 0x100000) (at0 0x200000) (at0 0x2002AC) any_clean_instrs md Rd Rx st').
  { apply (machine_ok_frame _ _ _ _ _ _ _ _ mi); try assumption.
    - intros a v1 v2 G1 G2. apply Bi in G1. apply Lf' in G2. lia.
    - intros a Ha.
      assert (S : 0x20000 <= Zmod.unsigned a < 0x22000 \/ 0x10000000 <= Zmod.unsigned a).
      { cbv [MinimalMMIO.isMMIOAddr] in Ha. cbn -[Zmod.unsigned Z.le Z.lt] in Ha.
        unfold isOTP, isPRCI, isGPIO0, isUART0, isSPI1 in Ha. lia. }
      split; [|split].
      + destruct (map.get mrd a) eqn:E; [apply Lf in E; lia|reflexivity].
      + destruct (map.get mrx a) eqn:E; [apply Lf' in E; lia|reflexivity].
      + intros I. apply Lx in I. lia. }
  assert (U : forall z, 0 <= z < 2 ^ 32 -> Zmod.unsigned (bits.of_Z 32 z) = z)
    by (intros; apply bits.unsigned_of_Z_small; assumption).
  assert (Hz : repeat Byte.xaa (128 + msglen) = pre ++ old) by (vm_compute; reflexivity).
  assert (HS : exists R, (arr (at0 0x200000) stk * R)%sep m).
  { destruct MOK as (HM & _). cbn [initial getMachine getMem] in HM.
    exists (eq md * SeparationLogic.program RV32IM (at0 0x100000) any_clean_instrs)%sep.
    assert (Q : (SeparationLogic.program RV32IM (at0 0x100000) any_clean_instrs * eq ms * eq md)%sep m).
    { exists (map.putmany mi ms), md. refine (conj _ (conj _ eq_refl)).
      - split; [reflexivity|]. intros k v1 v2 H1 H2. rewrite map.get_putmany_dec in H1.
        destruct (map.get ms k) eqn:Es; [exact (D3 k _ _ H2 Es)|exact (D2 k _ _ H2 H1)].
      - exists mi, ms. split; [split; [reflexivity|exact D1]|]. split; [exact Pm|reflexivity]. }
    assert (B : Lift1Prop.iff1 (arr (at0 0x200000) stk) (eq ms : ReportClosed.mem32 -> Prop)).
    { rewrite Ems0. apply bytes_at_large. rewrite Ls. discriminate. }
    pose proof (proj1 (sep_assoc _ _ _ m) Q) as Q1. apply sep_comm in Q1.
    pose proof (proj1 (sep_assoc _ _ _ m) Q1) as (ha & hb & Sp & Ha & Hb). exists ha, hb.
    exact (conj Sp (conj (proj2 (B ha) Ha) Hb)). }
  assert (HS' : exists R, (arr (at0 0x200000) stk * R)%sep (map.putmany m (map.putmany mrd mrx))).
  { destruct HS as (R & HR). exists (R * eq (map.putmany mrd mrx))%sep. apply (proj1 (sep_assoc _ _ _ _)).
    exists m, (map.putmany mrd mrx). split; [split; [reflexivity|exact D4]|]. split; [exact HR|reflexivity]. }
  assert (Sc : Forall (fun r => exists v, map.get regs r = Some v /\ v <> at0 0) scrubbed).
  { unfold scrubbed. repeat (apply Forall_cons || apply Forall_nil).
    (* [a6] porte l'adresse de [hk], qui dépend de [cont] *)
    9: (exists ahk; split; [subst regs; reflexivity|exact Hahk]).
    all: eexists; (split; [subst regs; reflexivity|]); intros E0; apply (f_equal Zmod.unsigned) in E0; vm_compute in E0;
      discriminate E0. }
  assert (Lm : Zmod.unsigned (at0 (Z.of_nat msglen)) = Z.of_nat msglen) by (vm_compute; reflexivity).
  exists st', (at0 0), (at0 a_buf), (at0 a_ob), (at0 (a_ob + 192)), (at0 (a_ob + 192 + 64)),
    (at0 (a_ob + 192 + 64 + 640)), ahk, (at0 a_img), (at0 (Z.of_nat msglen)), md.
  refine (conj MOK' (conj _ (conj eq_refl (conj eq_refl (conj _ (conj _ (conj HS' (conj Sc (conj _ (conj Lm _)))))))))).
  { change (getPc st') with (at0 (0x100000 + 7200)). unfold any_clean_pos. rewrite Zmod.of_Z_add. reflexivity. }
  { subst regs. reflexivity. }
  { subst regs. reflexivity. }
  { unfold desc, ReportClosed.at0 in L' |- *. eexists. rewrite Hz. subst a_ob a_buf a_img nk nd nn no ni. ecancel_assumption. }
  eapply runsToNonDet.runsTo_weaken.
  1: eapply (attest_any_key_clean_riscv (at0 0x100000) (at0 0x2002AC) (at0 0x300000) [] [] (at0 0) (at0 a_buf) (at0 a_ob) (at0 (a_ob + 192)) (at0 (a_ob + 192 + 64))
             (at0 (a_ob + 192 + 64 + 640)) ahk (at0 44) (bits.of_Z 32 nk) (at0 (44 + nk)) (bits.of_Z 32 nd)
             (at0 (44 + nk + nd)) (bits.of_Z 32 nn) (at0 (44 + nk + nd + nn)) (at0 (44 + nk + nd + nn + 64))
             (bits.of_Z 32 no) (at0 a_img) (bits.of_Z 32 ni) key131 E.dom E.nonce hs E.out E.image pre old obuf0 out0 work0 hk0 ks0 (emp True) [] md
             (at0 0x200000) Rd Rx st').
  - unfold desc, ReportClosed.at0 in L'. subst a_ob a_buf a_img nk nd nn no ni. ecancel_assumption.
  - apply U. lia.
  - apply U. lia.
  - apply U. lia.
  - apply U. lia.
  - apply U. vm_compute. split; [discriminate|reflexivity].
  - exact Hh.
  - exact Hpre.
  - exact Hol.
  - rewrite Hol. vm_compute. reflexivity.
  - exact Hob.
  - exact Ho0.
  - exact Hw.
  - exact Hks.
  - exact HK.
  - exact Hhk.
  - vm_compute. reflexivity.
  - change (getPc st') with (at0 (0x100000 + 7200)). unfold any_clean_pos. rewrite Zmod.of_Z_add. reflexivity.
  - subst regs. reflexivity.
  - vm_compute. reflexivity.
  - subst regs. reflexivity.
  - reflexivity.
  - reflexivity.
  - exact MOK'.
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
    + exists (SeparationLogic.program RV32IM (at0 0x100000) any_clean_instrs * Rd * Rx * eq mH')%sep.
      assert (I : Lift1Prop.iff1
        (SeparationLogic.program RV32IM (at0 0x100000) any_clean_instrs * arr (at0 0x200000) (repeat Byte.x00 684) *
         Rd * Rx * eq mH')%sep
        (arr (at0 0x200000) (repeat Byte.x00 684) *
         (SeparationLogic.program RV32IM (at0 0x100000) any_clean_instrs * Rd * Rx * eq mH'))%sep) by cancel.
      exact (proj1 (I _) HF).
    + exists mH'. eexists. split; [exact Hm|]. ecancel_assumption.
Qed.

Theorem any_clean_riscv_non_vide : temoin (emp True) (emp True).
Proof.
  apply (temoin_cadre (emp True) (emp True) map.empty map.empty []).
  all: try (split; [reflexivity|exact I]).
  all: intros a; intros; rewrite ?map.get_empty in *; try discriminate; contradiction.
Qed.

Print Assumptions any_clean_riscv_non_vide.
Check any_clean_riscv_non_vide.

(* Cadre non vide : 64 octets de données de l'appelant à 0xcc, et son code à l'adresse de retour (une boucle sur place). *)
Definition appelant : list Instruction := [IInstruction (Jal 0 0)].

Theorem any_clean_riscv_cadre_non_vide :
  temoin (arr (at0 0x400000) (repeat Byte.xcc 64)) (SeparationLogic.program RV32IM (at0 0x300000) appelant).
Proof.
  apply (temoin_cadre _ _ (map.of_list_word_at (at0 0x400000) (repeat Byte.xcc 64))
           (map.of_list_word_at (at0 0x300000) (bytes_of appelant))
           (List.map (fun n => at0 (0x300000 + Z.of_nat n)) (seq 0 4))).
  - apply bytes_at_large; [vm_compute; discriminate|reflexivity].
  - apply prog_mem; [|lia|reflexivity|vm_compute; reflexivity].
    repeat constructor; vm_compute; repeat split; try discriminate; try reflexivity; auto.
  - intros a v G. apply range in G; [|lia|vm_compute; reflexivity].
    change (Z.of_nat (List.length (bytes_of appelant))) with 4 in G.
    apply in_map_iff. exists (Z.to_nat (Zmod.unsigned a - 0x300000)). split.
    + rewrite Z2Nat.id by lia. replace (0x300000 + (Zmod.unsigned a - 0x300000)) with (Zmod.unsigned a) by lia.
      apply Zmod.of_Z_unsigned.
    + apply in_seq. lia.
  - intros a v G. apply range in G; [|lia|vm_compute; reflexivity].
    change (Z.of_nat (List.length (repeat Byte.xcc 64))) with 64 in G. lia.
  - intros a Ha. apply in_map_iff in Ha. destruct Ha as (n & <- & Hn). apply in_seq in Hn.
    rewrite bits.unsigned_of_Z_small by lia. lia.
  - intros a v1 v2 G1 G2. apply range in G1; [|lia|vm_compute; reflexivity]. apply range in G2; [|lia|vm_compute; reflexivity].
    change (Z.of_nat (List.length (bytes_of appelant))) with 4 in G2. lia.
Qed.

Print Assumptions any_clean_riscv_cadre_non_vide.
Check any_clean_riscv_cadre_non_vide.

(** ---- cas fautifs : la prémisse violée est réfutée ---- *)

(* Une pile plus courte d'un mot ne satisfait pas la prémisse de taille. *)
Lemma any_clean_short_stack_refused (lo hi : bits 32) :
  Zmod.unsigned (Zmod.sub hi lo) = any_frame_bytes - 4 -> Zmod.unsigned (Zmod.sub hi lo) <> any_frame_bytes.
Proof. unfold any_frame_bytes. intros -> H. discriminate H. Qed.

(* Sans octet de code à l'adresse de chargement, [machine_ok] est faux, quels que soient pile et données. *)
Lemma any_clean_no_code_refused (p lo hi : bits 32) mH (Rdata Rexec : ReportClosed.mem32 -> Prop) (m : MetricRiscvMachine) :
  map.get (getMem m) p = None -> ~ LowerPipeline.machine_ok p lo hi any_clean_instrs mH Rdata Rexec m.
Proof.
  intros G (S & _).
  assert (N : any_clean_instrs <> []).
  { intros E0. assert (C : (0 <? List.length any_clean_instrs)%nat = true) by (vm_compute; reflexivity).
    rewrite E0 in C. discriminate C. }
  revert G S N. generalize any_clean_instrs as l. intros [|i l] G S N; [congruence|].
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

Print Assumptions any_clean_short_stack_refused.
Print Assumptions any_clean_no_code_refused.
