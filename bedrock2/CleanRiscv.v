(** L'enveloppe de CleanCode.v sur la machine de riscv-coq : appel d'[attest_measured_wiped], puis pile et registres
    de travail mis à zéro, puis retour. La pile donnée fait exactement [frame_bytes] octets (une pile plus grande
    irait dans [Rdata], donc prouvée intacte). La trace de fuite n'est pas dans la conclusion. *)
From Stdlib Require Import ZArith List String Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.SortedList coqutil.Map.SortedListZ
  coqutil.Map.SortedListWord coqutil.Byte coqutil.Word.LittleEndianList coqutil.Word.Properties.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline compiler.util.Common.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Spec.Primitives riscv.Spec.MetricPrimitives riscv.Platform.Run.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Spec.LeakageOfInstr.
Require Import compiler.MemoryLayout compiler.StringNameGen compiler.MMIO bedrock2.FE310CSemantics.
Require Import bedrock2.Syntax bedrock2.Semantics bedrock2.LeakageSemantics.
Require Import bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars.
Require Import compiler.SeparationLogic compiler.GoFlatToRiscv compiler.DivisibleBy4 compiler.RunInstruction.
Require Import coqutil.Word.SimplWordExpr.
Require compiler.FlatToRiscvCommon compiler.LowerPipeline.
From AizelinSB Require Import Sha512Mem Sha512Sched.
From AizelinSB Require Sha512.
From Attest Require Encodage.
From AizelinHmac Require Import HmacMain ReportClosed WipeMain FullMain FullClosed FullSize FullRiscv CleanCode.
Import ListNotations.
Open Scope Z_scope. Open Scope string_scope. Open Scope list_scope.
Local Open Scope ilist_scope.

Local Existing Instance coqutil.Map.SortedListString.map.
Local Existing Instance coqutil.Map.SortedListString.ok.
Local Existing Instance ReportClosed.mem32.
Local Existing Instance ReportClosed.mem32_ok.
Local Existing Instance FullRiscv.localsL32.
Local Existing Instance FullRiscv.localsL32_ok.
Local Instance RV32I_bitwidth : FlatToRiscvCommon.bitwidth_iset 32 RV32IM := eq_refl.

Local Notation arr := (array ptsto (bits.of_Z 32 1)).
Module EN := Attest.Encodage.
Local Notation w32 z := (bits.of_Z 32 z).
Local Notation bytes a l := (array ptsto (bits.of_Z 32 1) a l).
Local Notation rmem := ReportClosed.mem32.
Local Notation prog a l := (compiler.SeparationLogic.program RV32IM a l).

Add Ring wring_clean : (Zmod.ring_theory (Z.pow_pos 2 32))
  (preprocess [autorewrite with rew_word_morphism], morphism (word.ring_morph (width := 32)), constants [word_cst]).

(** ---- arithmétique d'adresses et découpage de la mémoire ---- *)

Lemma add_add (a : bits 32) x y : Zmod.add (Zmod.add a (w32 x)) (w32 y) = Zmod.add a (w32 (x + y)).
Proof. rewrite <- Zmod.add_assoc, <- Zmod.of_Z_add. reflexivity. Qed.

Lemma next_pos (a : bits 32) (k : nat) :
  Zmod.add (Zmod.add a (w32 (4 * Z.of_nat k))) (w32 4) = Zmod.add a (w32 (4 * Z.of_nat (S k))).
Proof. rewrite add_add. do 2 f_equal. lia. Qed.

Lemma aligned_add (a : bits 32) c :
  Zmod.unsigned a mod 4 = 0 -> c mod 4 = 0 -> Zmod.unsigned (Zmod.add a (w32 c)) mod 4 = 0.
Proof.
  intros Ha Hc. rewrite Zmod.unsigned_add, bits.unsigned_of_Z.
  assert (D : (4 | 2 ^ 32)) by (exists (2 ^ 30); reflexivity).
  rewrite <- Znumtheory.Zmod_div_mod by (try assumption; lia).
  rewrite Z.add_mod by lia. rewrite Ha, <- Znumtheory.Zmod_div_mod by (try assumption; lia).
  rewrite Hc. reflexivity.
Qed.

Lemma bytes_app (a : bits 32) l1 l2 :
  iff1 (bytes a (l1 ++ l2)) (sep (bytes a l1) (bytes (Zmod.add a (w32 (Z.of_nat (List.length l1)))) l2) : rmem -> Prop).
Proof.
  rewrite array_append.
  replace (Zmod.add a (w32 (Zmod.unsigned (w32 1) * Z.of_nat (List.length l1))))
    with (Zmod.add a (w32 (Z.of_nat (List.length l1)))) by (do 2 f_equal; rewrite bits.unsigned_of_Z_small; lia).
  reflexivity.
Qed.

Lemma bytes_at (a : bits 32) (l : list byte) : Z.of_nat (List.length l) <= 600 ->
  iff1 (bytes a l) (eq (map.of_list_word_at a l) : rmem -> Prop).
Proof.
  intros H. apply Array.array1_iff_eq_of_list_word_at; try discriminate.
  - exact mem32_ok.
  - change (2 ^ 32) with 4294967296; lia.
Qed.

Lemma sep_r (P A B : rmem -> Prop) m : iff1 A B -> (P * A)%sep m -> (P * B)%sep m.
Proof.
  intros E (a & b & Hs & HP & HA). exists a, b. refine (conj Hs (conj HP _)). apply E. exact HA.
Qed.

Lemma footpr_iff (A B : rmem -> Prop) s :
  iff1 A B -> subset (footpr B) s -> subset (footpr A) s.
Proof. intros E H x Hx. apply H. intros m Hm. apply Hx. apply E. exact Hm. Qed.

Lemma prog_nth (a : bits 32) (l : list Instruction) n i :
  nth_error l n = Some i ->
  exists R : rmem -> Prop, iff1 (prog a l) (prog (Zmod.add a (w32 (4 * Z.of_nat n))) [i] * R)%sep.
Proof.
  intros H. destruct (nth_error_split l n H) as (l1 & l2 & -> & <-).
  eexists. unfold compiler.SeparationLogic.program.
  change (l1 ++ i :: l2) with (l1 ++ [i] ++ l2). rewrite !array_append.
  replace (Zmod.add a (w32 (Zmod.unsigned (w32 4) * Z.of_nat (List.length l1))))
    with (Zmod.add a (w32 (4 * Z.of_nat (List.length l1)))) by (do 2 f_equal; rewrite bits.unsigned_of_Z_small; lia).
  cancel.
Qed.

(** ---- [Addi] et [Sw] avec [x0] comme source (non couverts par RunInstruction) ---- *)

Section X0.
  Context {mem : map.map (bits 32) byte} {mem_ok : map.ok mem}.
  Context {M : Type -> Type} {MM : Monad M} {RVM : RiscvProgramWithLeakage M (bits 32)}
    {PRParams : PrimitivesParams M MetricRiscvMachine} {PR : MetricPrimitives PRParams}.

  Add Ring wring32 : (Zmod.ring_theory (Z.pow_pos 2 32))
      (preprocess [autorewrite with rew_word_morphism],
       morphism (word.ring_morph (width := 32)),
       constants [word_cst]).

  (* copie des tactiques de RunInstruction, locales à sa section *)
  Ltac sim_step :=
    first [ eapply go_storeWord_sep; simpl; [sidecondition..|intros]
          | simpl_modu4_0
          | simulate_step ].
  Local Arguments Zmod.eqb : simpl never.
  Local Arguments invalidateWrittenXAddrs : simpl never.
  Ltac start :=
    repeat intro;
    match goal with H : iff1 ?x _ |- _ => is_var x; apply iff1ToEq in H; subst x end;
    get_run1_valid_for_free;
    match goal with m : MetricRiscvMachine |- _ => destruct_RiscvMachine m end;
    simpl in *; subst; repeat sim_step; simpl; repeat rewrite Z.eqb_refl;
    repeat match goal with
      | |- _ /\ _ => split
      | |- _ => solve [auto]
      end.

  Lemma run_Addi_x0 (rd imm : Z) (m : MetricRiscvMachine) (Exec R Rexec : mem -> Prop) :
    valid_register rd ->
    getNextPc m = Zmod.add (getPc m) (w32 4) ->
    subset (footpr Exec) (of_list (getXAddrs m)) ->
    iff1 Exec (compiler.SeparationLogic.program RV32IM (getPc m) [[Addi rd 0 imm]] * Rexec)%sep ->
    (Exec * R)%sep (getMem m) ->
    valid_machine m ->
    mcomp_sat (run1 RV32IM) m (fun m' =>
      getRegs m' = map.put (getRegs m) rd (w32 imm) /\ getLog m' = getLog m /\ getMem m' = getMem m /\
      getXAddrs m' = getXAddrs m /\ getPc m' = getNextPc m /\ getNextPc m' = Zmod.add (getPc m') (w32 4) /\
      valid_machine m').
  Proof.
    start. rewrite <- Zmod.of_Z_add. reflexivity.
  Qed.

  Lemma run_Sw_x0 (base addr : bits 32) (v_old : bits 32) (rs1 ofs : Z) (m : MetricRiscvMachine)
      (Exec R Rexec : mem -> Prop) :
    valid_register rs1 ->
    getNextPc m = Zmod.add (getPc m) (w32 4) ->
    map.get (getRegs m) rs1 = Some base ->
    addr = Zmod.add base (w32 ofs) ->
    subset (footpr Exec) (of_list (getXAddrs m)) ->
    iff1 Exec (compiler.SeparationLogic.program RV32IM (getPc m) [[Sw rs1 0 ofs]] * Rexec)%sep ->
    (Exec * eq (map.of_list_word_at addr (le_split 4 (Zmod.unsigned v_old))) * R)%sep (getMem m) ->
    valid_machine m ->
    mcomp_sat (run1 RV32IM) m (fun m' =>
      getRegs m' = getRegs m /\ getLog m' = getLog m /\ subset (footpr Exec) (of_list (getXAddrs m')) /\
      (Exec * eq (map.of_list_word_at addr (le_split 4 0)) * R)%sep (getMem m') /\
      getPc m' = getNextPc m /\ getNextPc m' = Zmod.add (getPc m') (w32 4) /\ valid_machine m').
  Proof.
    start.
    1: exact H1. 1: exact H1. 1: unfold sepclause_of_map; reflexivity.
    change (Zmod.unsigned (Zmod.of_Z (Z.pow_pos 2 32) (Zmod.unsigned (Zmod.of_Z (Z.pow_pos 2 32) 0)))) with 0 in *.
    unfold sepclause_of_map in *. use_sep_assumption; cancel.
  Qed.
End X0.

(** ---- pas de l'enveloppe, sur un état abstrait à la position [k] ---- *)

Section Steps.
  Variables (base : bits 32) (Exec : rmem -> Prop) (t : Semantics.trace).
  (* [prg] : le code de l'enveloppe (aussi utilisé par AnyCleanRiscv.v, avec une pile plus grande). *)
  Context {prg : list Instruction}.
  Hypothesis Hcode : forall n i, nth_error prg n = Some i ->
    exists R : rmem -> Prop, iff1 Exec (prog (Zmod.add base (w32 (4 * Z.of_nat n))) [i] * R)%sep.

  Definition St (k : nat) (regs : localsL32) (D : rmem -> Prop) (m : MetricRiscvMachine) : Prop :=
    getPc m = Zmod.add base (w32 (4 * Z.of_nat k)) /\ getNextPc m = Zmod.add (getPc m) (w32 4) /\
    getRegs m = regs /\ getLog m = t /\ (Exec * D)%sep (getMem m) /\
    subset (footpr Exec) (of_list (getXAddrs m)) /\ valid_machine m.

  Ltac code := match goal with
    | H : nth_error prg ?n = Some ?i, E : getPc ?m = _ |- _ =>
        let R := fresh "Rx" in let HR := fresh "HR" in
        destruct (Hcode n i H) as (R & HR); rewrite <- E in HR
    end.

  Lemma st_addi k rd rs imm v regs D m (Q : MetricRiscvMachine -> Prop) :
    nth_error prg k = Some (IInstruction (Addi rd rs imm)) -> valid_register rd -> valid_register rs ->
    map.get regs rs = Some v -> St k regs D m ->
    (forall m', St (S k) (map.put regs rd (Zmod.add v (w32 imm))) D m' ->
                (getTrace m <> None -> getTrace m' <> None) -> FlatToRiscvCommon.runsTo m' Q) ->
    FlatToRiscvCommon.runsTo m Q.
  Proof.
    intros Hi Hrd Hrs Hv (Hpc & Hn & Hr & Hl & Hm & Hx & Hok) K. rewrite <- Hr in Hv. code.
    eapply runsToNonDet.runsToStep.
    { eapply run_Addi with (Exec := Exec) (R := D) (rd := rd) (rs := rs) (imm := imm); eassumption. }
    cbv beta. intros mid (Er & El & Em & Ex & Ep & En & _ & Et & Hv').
    apply K.
    - unfold St. rewrite Er, El, Em, Ex, Hr. refine (conj _ (conj En (conj eq_refl (conj Hl (conj Hm (conj Hx Hv')))))).
      rewrite Ep, Hn, Hpc. apply next_pos.
    - intros T. rewrite Et. unfold final_trace. destruct (getTrace m); [|congruence]. cbn. discriminate.
  Qed.

  Lemma st_zero k rd regs D m (Q : MetricRiscvMachine -> Prop) :
    nth_error prg k = Some (IInstruction (Addi rd 0 0)) -> valid_register rd -> St k regs D m ->
    (forall m', St (S k) (map.put regs rd (w32 0)) D m' -> FlatToRiscvCommon.runsTo m' Q) ->
    FlatToRiscvCommon.runsTo m Q.
  Proof.
    intros Hi Hrd (Hpc & Hn & Hr & Hl & Hm & Hx & Hok) K. code.
    eapply runsToNonDet.runsToStep.
    { eapply run_Addi_x0 with (Exec := Exec) (R := D) (rd := rd); eassumption. }
    cbv beta. intros mid (Er & El & Em & Ex & Ep & En & Hv').
    apply K. unfold St. rewrite Er, El, Em, Ex, Hr. refine (conj _ (conj En (conj eq_refl (conj Hl (conj Hm (conj Hx Hv')))))).
    rewrite Ep, Hn, Hpc. apply next_pos.
  Qed.

  Lemma st_sw k rs1 rs2 ofs a v (vold : bits 32) regs D R m (Q : MetricRiscvMachine -> Prop) :
    nth_error prg k = Some (IInstruction (Sw rs1 rs2 ofs)) -> valid_register rs1 -> valid_register rs2 ->
    map.get regs rs1 = Some a -> map.get regs rs2 = Some v ->
    iff1 D (eq (map.of_list_word_at (Zmod.add a (w32 ofs)) (le_split 4 (Zmod.unsigned vold))) * R)%sep ->
    St k regs D m ->
    (forall m', St (S k) regs (eq (map.of_list_word_at (Zmod.add a (w32 ofs)) (le_split 4 (Zmod.unsigned v))) * R)%sep m' ->
                (getTrace m <> None -> getTrace m' <> None) -> FlatToRiscvCommon.runsTo m' Q) ->
    FlatToRiscvCommon.runsTo m Q.
  Proof.
    intros Hi H1 H2 Ha Hv HD (Hpc & Hn & Hr & Hl & Hm & Hx & Hok) K. rewrite <- Hr in Ha, Hv. code.
    eapply runsToNonDet.runsToStep.
    { eapply run_Sw with (Exec := Exec) (R := R) (v_old := vold) (rs1 := rs1) (rs2 := rs2) (ofs := ofs); try eassumption; [reflexivity|].
      unfold sepclause_of_map. apply sep_assoc. exact (sep_r _ _ _ _ HD Hm). }
    cbv beta. intros mid (Er & El & Ex & Em & Ep & En & _ & Et & Hv').
    apply K.
    - unfold St. rewrite Er, El, Hr. refine (conj _ (conj En (conj eq_refl (conj Hl (conj _ (conj Ex Hv')))))).
      + rewrite Ep, Hn, Hpc. apply next_pos.
      + unfold sepclause_of_map in Em. ecancel_assumption.
    - intros T. rewrite Et. unfold final_trace. destruct (getTrace m); [|congruence]. cbn. discriminate.
  Qed.

  Lemma st_sw_zero k rs1 ofs a (vold : bits 32) regs D R m (Q : MetricRiscvMachine -> Prop) :
    nth_error prg k = Some (IInstruction (Sw rs1 0 ofs)) -> valid_register rs1 ->
    map.get regs rs1 = Some a ->
    iff1 D (eq (map.of_list_word_at (Zmod.add a (w32 ofs)) (le_split 4 (Zmod.unsigned vold))) * R)%sep ->
    St k regs D m ->
    (forall m', St (S k) regs (eq (map.of_list_word_at (Zmod.add a (w32 ofs)) (le_split 4 0)) * R)%sep m' ->
                FlatToRiscvCommon.runsTo m' Q) ->
    FlatToRiscvCommon.runsTo m Q.
  Proof.
    intros Hi H1 Ha HD (Hpc & Hn & Hr & Hl & Hm & Hx & Hok) K. rewrite <- Hr in Ha. code.
    eapply runsToNonDet.runsToStep.
    { eapply run_Sw_x0 with (Exec := Exec) (R := R) (v_old := vold) (rs1 := rs1) (ofs := ofs); try eassumption; [reflexivity|].
      pose proof (sep_r _ _ _ _ HD Hm). ecancel_assumption. }
    cbv beta. intros mid (Er & El & Ex & Em & Ep & En & Hv').
    apply K. unfold St. rewrite Er, El, Hr. refine (conj _ (conj En (conj eq_refl (conj Hl (conj _ (conj Ex Hv')))))).
    - rewrite Ep, Hn, Hpc. apply next_pos.
    - ecancel_assumption.
  Qed.

  Lemma st_lw k rd rs1 ofs a (v : bits 32) regs D R m (Q : MetricRiscvMachine -> Prop) :
    nth_error prg k = Some (IInstruction (Lw rd rs1 ofs)) -> valid_register rd -> valid_register rs1 ->
    map.get regs rs1 = Some a ->
    iff1 D (eq (map.of_list_word_at (Zmod.add a (w32 ofs)) (le_split 4 (Zmod.unsigned v))) * R)%sep ->
    St k regs D m ->
    (forall m', St (S k) (map.put regs rd v) D m' -> FlatToRiscvCommon.runsTo m' Q) ->
    FlatToRiscvCommon.runsTo m Q.
  Proof.
    intros Hi Hd H1 Ha HD (Hpc & Hn & Hr & Hl & Hm & Hx & Hok) K. rewrite <- Hr in Ha. code.
    eapply runsToNonDet.runsToStep.
    { eapply (run_Lw_unsigned RV32IM eq_refl) with (Exec := Exec) (R := R) (v := v) (rd := rd) (rs := rs1) (ofs := ofs); try eassumption; [reflexivity|].
      unfold sepclause_of_map. apply sep_assoc. exact (sep_r _ _ _ _ HD Hm). }
    cbv beta. intros mid (Er & El & Em & Ex & Ep & En & _ & _ & Hv').
    apply K. unfold St. rewrite Er, El, Em, Ex, Hr.
    refine (conj _ (conj En (conj _ (conj Hl (conj Hm (conj Hx Hv')))))).
    - rewrite Ep, Hn, Hpc. apply next_pos.
    - unfold id. rewrite Zmod.of_Z_unsigned. reflexivity.
  Qed.

  (** Les mots de la pile, du plus haut au plus bas : [n] restent, [j] sont déjà à zéro. *)
  Lemma stack_loop (n_mots : nat)
    (stack_code : forall j, (j < n_mots)%nat -> nth_error prg (5 + j) = Some (IInstruction (Sw 2 0 (-4 * Z.of_nat (S j)))))
    (lo : bits 32) (regs : localsL32) (D0 : rmem -> Prop) (Q : MetricRiscvMachine -> Prop) :
    map.get regs 2 = Some (Zmod.add lo (w32 (4 * Z.of_nat n_mots))) ->
    (forall m', St (5 + n_mots) regs (bytes lo (repeat Byte.x00 (4 * n_mots)) * D0)%sep m' -> FlatToRiscvCommon.runsTo m' Q) ->
    forall (n j : nat) (l : list byte) m, (n + j = n_mots)%nat -> List.length l = (4 * n)%nat ->
    St (5 + j) regs (bytes lo l * bytes (Zmod.add lo (w32 (4 * Z.of_nat n))) (repeat Byte.x00 (4 * j)) * D0)%sep m ->
    FlatToRiscvCommon.runsTo m Q.
  Proof.
    intros Hsp K. induction n as [|n IH]; intros j l m Hnj Hl HS.
    - apply K. replace j with n_mots in HS by lia. destruct l; [|discriminate Hl].
      replace (Zmod.add lo (w32 (4 * Z.of_nat 0))) with lo in HS
        by (change (4 * Z.of_nat 0) with 0; symmetry; apply Zmod.add_0_r).
      destruct HS as (A & B & C & E & F & G). refine (conj A (conj B (conj C (conj E (conj _ G))))).
      cbn [array] in F. ecancel_assumption.
    - set (l1 := firstn (4 * n) l). set (l2 := skipn (4 * n) l).
      assert (L1 : List.length l1 = (4 * n)%nat) by (unfold l1; rewrite length_firstn; lia).
      assert (L2 : List.length l2 = 4%nat) by (unfold l2; rewrite length_skipn; lia).
      replace l with (l1 ++ l2) in HS by apply firstn_skipn.
      set (a := Zmod.add lo (w32 (4 * Z.of_nat n))).
      assert (A : Zmod.add (Zmod.add lo (w32 (4 * Z.of_nat n_mots))) (w32 (-4 * Z.of_nat (S j))) = a)
        by (rewrite add_add; unfold a; do 2 f_equal; lia).
      set (vold := w32 (le_combine l2)).
      assert (Ev : le_split 4 (Zmod.unsigned vold) = l2).
      { unfold vold. rewrite bits.unsigned_of_Z_small.
        - rewrite <- L2. apply split_le_combine.
        - pose proof (le_combine_bound l2) as B. rewrite L2 in B. exact B. }
      eapply (st_sw_zero (5 + j) 2 (-4 * Z.of_nat (S j))) with (vold := vold)
        (R := (bytes lo l1 * bytes (Zmod.add lo (w32 (4 * Z.of_nat (S n)))) (repeat Byte.x00 (4 * j)) * D0)%sep);
        [apply stack_code; lia|split; lia|exact Hsp| |exact HS|].
      { rewrite A, Ev. rewrite (bytes_app lo l1 l2), L1. rewrite <- (bytes_at a l2) by lia.
        replace (Z.of_nat (4 * n)) with (4 * Z.of_nat n) by lia. fold a. cancel. }
      intros m' H'. apply (IH (S j) l1); [lia|exact L1|].
      replace (5 + S j)%nat with (S (5 + j)) by lia.
      destruct H' as (B1 & B2 & B3 & B4 & B5 & B6). refine (conj B1 (conj B2 (conj B3 (conj B4 (conj _ B6))))).
      eapply sep_r; [|exact B5]. rewrite A. change (le_split 4 0) with (repeat Byte.x00 4).
      rewrite <- (bytes_at a (repeat Byte.x00 4)) by (cbn; lia).
      replace (4 * S j)%nat with (4 + 4 * j)%nat by lia. rewrite repeat_app.
      rewrite (bytes_app (Zmod.add lo (w32 (4 * Z.of_nat n))) (repeat Byte.x00 4) (repeat Byte.x00 (4 * j))), repeat_length.
      replace (Zmod.add (Zmod.add lo (w32 (4 * Z.of_nat n))) (w32 (Z.of_nat 4)))
        with (Zmod.add lo (w32 (4 * Z.of_nat (S n)))) by (rewrite add_add; do 2 f_equal; lia).
      fold a. cancel.
  Qed.

  Definition zero_regs (l : list Z) (regs : localsL32) : localsL32 :=
    fold_left (fun g r => map.put g r (w32 0)) l regs.

  Lemma regs_loop (D : rmem -> Prop) (Q : MetricRiscvMachine -> Prop) :
    forall (l : list Z) (k : nat) regs m,
    (forall i r, nth_error l i = Some r -> nth_error prg (k + i) = Some (IInstruction (Addi r 0 0))) ->
    Forall valid_register l -> St k regs D m ->
    (forall m', St (k + List.length l) (zero_regs l regs) D m' -> FlatToRiscvCommon.runsTo m' Q) ->
    FlatToRiscvCommon.runsTo m Q.
  Proof.
    induction l as [|r l IH]; intros k regs m Hn Hv HS K.
    - apply K. cbn. rewrite Nat.add_0_r. exact HS.
    - inversion Hv; subst. eapply st_zero with (rd := r); [|assumption|exact HS|].
      { specialize (Hn 0%nat r eq_refl). rewrite Nat.add_0_r in Hn. exact Hn. }
      intros m' H'. eapply (IH (S k)); [|assumption|exact H'|].
      + intros i x Hx. specialize (Hn (S i) x Hx). replace (S k + i)%nat with (k + S i)%nat by lia. exact Hn.
      + intros m'' H''. apply K. cbn [List.length zero_regs fold_left].
        replace (k + S (List.length l))%nat with (S k + List.length l)%nat by lia. exact H''.
  Qed.
End Steps.

Lemma stack_code (j : nat) : (j < 150)%nat ->
  nth_error wrapper (5 + j) = Some (IInstruction (Sw 2 0 (-4 * Z.of_nat (S j)))).
Proof.
  intros H. unfold wrapper. rewrite nth_error_app2 by (cbn; lia).
  replace (5 + j - List.length wrap_call)%nat with j by (cbn; lia).
  rewrite nth_error_app1 by (unfold wrap_stack; rewrite length_map, length_seq; lia).
  unfold wrap_stack. rewrite nth_error_map, nth_error_seq.
  replace (j <? 150)%nat with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity.
Qed.

Lemma get_zero_regs (l : list Z) : forall (regs : localsL32) x,
  map.get (zero_regs l regs) x = if existsb (Z.eqb x) l then Some (w32 0) else map.get regs x.
Proof.
  induction l as [|r l IH]; intros regs x; [reflexivity|].
  cbn [zero_regs fold_left existsb]. fold (zero_regs l (map.put regs r (w32 0))). rewrite IH.
  rewrite map.get_put_dec. destruct (Z.eqb_spec x r); destruct (Z.eqb_spec r x); try congruence;
    destruct (existsb (Z.eqb x) l); reflexivity.
Qed.

Lemma regs_code i r : nth_error scrubbed i = Some r ->
  nth_error wrapper (155 + i) = Some (IInstruction (Addi r 0 0)).
Proof.
  intros H. assert (Hi : (i < List.length scrubbed)%nat) by (apply nth_error_Some; congruence).
  unfold wrapper. rewrite nth_error_app2 by (cbn; lia).
  change (List.length wrap_call) with 5%nat.
  rewrite nth_error_app2 by (change (List.length wrap_stack) with 150%nat; lia).
  change (List.length wrap_stack) with 150%nat.
  replace (155 + i - 5 - 150)%nat with i by lia.
  rewrite nth_error_app1 by (unfold wrap_regs; rewrite length_map; exact Hi).
  unfold wrap_regs. rewrite nth_error_map, H. reflexivity.
Qed.

(* Tout registre sauvegardé par l'appelant est [ra], [a0] ou effacé. *)
Lemma scrub_complete r : 0 < r < 32 -> reg_class.caller_saved r ->
  r = 1 \/ r = 10 \/ existsb (Z.eqb r) scrubbed = true.
Proof.
  intros Hr Hc.
  assert (A : forallb (fun r => match reg_class.get r with
                                | reg_class.ra | reg_class.temp | reg_class.arg =>
                                    orb (orb (r =? 1)%Z (r =? 10)%Z) (existsb (Z.eqb r) scrubbed)
                                | _ => true end) (List.map Z.of_nat (seq 1 31)) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in A. specialize (A r).
  assert (I : In r (List.map Z.of_nat (seq 1 31))).
  { apply in_map_iff. exists (Z.to_nat r). split; [lia|apply in_seq; lia]. }
  specialize (A I). unfold reg_class.caller_saved in Hc.
  destruct (reg_class.get r); try contradiction;
    apply Bool.orb_true_iff in A; destruct A as [A|A]; auto; apply Bool.orb_true_iff in A;
    destruct A as [A|A]; apply Z.eqb_eq in A; auto.
Qed.

Lemma scrub_sound r : existsb (Z.eqb r) scrubbed = true -> 0 < r < 32 /\ reg_class.caller_saved r /\ r <> 1 /\ r <> 10.
Proof.
  intros H. apply existsb_exists in H. destruct H as (x & Hx & E). apply Z.eqb_eq in E. subst x.
  cbn [scrubbed In] in Hx.
  repeat (destruct Hx as [<-|Hx]; [repeat split; try lia; exact I|]). destruct Hx.
Qed.

(** ---- le théorème ---- *)

Theorem attest_clean_riscv (p_funcs stack_hi ret_addr : bits 32) (kH : list leakage_event) (kL : list LeakageEvent) :
  forall (d buf ob out kp ws key klen adom dlen an nlen ah ao olen aimg ilen : bits 32)
    (kb dm nc h0 ot img pre old obuf o0 work : list Init.Byte.byte) (ks : list (bits 32 * bits 32))
    (R : ReportClosed.mem32 -> Prop) t mH (stack_lo : bits 32) (Rdata Rexec : ReportClosed.mem32 -> Prop)
    (initial : MetricRiscvMachine),
  (* les prémisses du contrat source *)
  (array scalar (bits.of_Z 32 4) d [key; klen; adom; dlen; an; nlen; ah; ao; olen; aimg; ilen] * arr key kb * arr adom dm *
   arr an nc * arr ah h0 * arr ao ot * arr aimg img * arr buf (pre ++ old) * arr ob obuf * arr out o0 * parr kp ks * arr ws work *
   R)%sep mH ->
  Zmod.unsigned klen = Z.of_nat (List.length kb) -> Zmod.unsigned dlen = Z.of_nat (List.length dm) ->
  Zmod.unsigned nlen = Z.of_nat (List.length nc) -> Zmod.unsigned olen = Z.of_nat (List.length ot) ->
  Zmod.unsigned ilen = Z.of_nat (List.length img) ->
  (List.length kb <= 128)%nat -> List.length h0 = 64%nat -> List.length pre = 128%nat ->
  List.length old = (96 + List.length dm + List.length nc + List.length ot)%nat ->
  128 + Z.of_nat (List.length old) < 2 ^ 32 -> List.length obuf = 192%nat -> List.length o0 = 64%nat ->
  List.length work = 1024%nat -> List.length ks = 80%nat -> vals ks = AizelinSB.Sha512.K ->
  (* la machine : pile d'exactement [frame_bytes] octets, appel de l'enveloppe *)
  Zmod.unsigned (Zmod.sub stack_hi stack_lo) = frame_bytes ->
  getPc initial = Zmod.add p_funcs (bits.of_Z 32 clean_pos) ->
  map.get (getRegs initial) RegisterNames.ra = Some ret_addr ->
  Zmod.unsigned ret_addr mod 4 = 0 ->
  LowerPipeline.arg_regs_contain (getRegs initial) [d; buf; ob; out; kp; ws] ->
  getLog initial = t ->
  getTrace initial = Some kL ->
  LowerPipeline.machine_ok p_funcs stack_lo stack_hi clean_instrs mH Rdata Rexec initial ->
  FlatToRiscvCommon.runsTo initial (fun final : MetricRiscvMachine =>
    exists (mH' : ReportClosed.mem32) (len : bits 32),
      (compiler.SeparationLogic.program RV32IM p_funcs clean_instrs * arr stack_lo (repeat Byte.x00 600) *
       Rdata * Rexec * eq mH')%sep (getMem final) /\
      (array scalar (bits.of_Z 32 4) d [key; klen; adom; dlen; an; nlen; ah; ao; olen; aimg; ilen] * arr key kb * arr adom dm *
       arr an nc * arr ah (EN.SHA512 img) * arr ao ot * arr aimg img *
       arr buf (zeros (128 + List.length (EN.message dm nc (EN.SHA512 img) ot))) * arr ob (zeros 192) *
       arr out (EN.HMAC kb (EN.message dm nc (EN.SHA512 img) ot)) * parr kp ks * arr ws (zeros 1024) * R)%sep mH' /\
      Zmod.unsigned len = Z.of_nat (List.length (EN.message dm nc (EN.SHA512 img) ot)) /\
      (forall r, 0 < r < 32 ->
         (r = 10 -> map.get (getRegs final) r = Some len) /\
         (r = 1 -> map.get (getRegs final) r = Some ret_addr) /\
         (r = 2 -> map.get (getRegs final) r = Some stack_hi) /\
         (reg_class.caller_saved r -> r <> 1 -> r <> 10 -> map.get (getRegs final) r = Some (bits.of_Z 32 0)) /\
         (~ reg_class.caller_saved r -> map.get (getRegs final) r = map.get (getRegs initial) r)) /\
      getPc final = ret_addr /\
      getLog final = t /\
      LowerPipeline.machine_ok p_funcs stack_lo stack_hi clean_instrs mH' Rdata Rexec final).
Proof.
  intros d buf ob out kp ws key klen adom dlen an nlen ah ao olen aimg ilen kb dm nc h0 ot img pre old obuf o0 work ks
    R t mH lo Rdata Rexec initial HmH Hk1 Hk2 Hk3 Hk4 Hk5 Hk6 Hk7 Hk8 Hk9 Hk10 Hk11 Hk12 Hk13 Hk14 Hk15
    Hsz Hpc Hra Hraa Hargs Hlog Htrace (HM & HX & Hal & Hnpc & Hregs & Hsp & Hvalid).
  change frame_bytes with 600 in Hsz.
  assert (Ehi : stack_hi = Zmod.add lo (w32 600)).
  { rewrite <- Hsz, Zmod.of_Z_unsigned. ring. }
  set (base := Zmod.add p_funcs (w32 clean_pos)).
  set (Exec := (prog p_funcs instrs * (prog base wrapper * Rexec))%sep).
  assert (Eimg : iff1 (prog p_funcs clean_instrs) (prog p_funcs instrs * prog base wrapper : rmem -> Prop)%sep).
  { unfold clean_instrs, compiler.SeparationLogic.program. rewrite array_append. unfold base.
    replace (Zmod.add p_funcs (w32 (Zmod.unsigned (w32 4) * Z.of_nat (List.length instrs))))
      with (Zmod.add p_funcs (w32 clean_pos))
      by (do 2 f_equal; rewrite bits.unsigned_of_Z_small by lia; symmetry; apply clean_pos_ok).
    reflexivity. }
  assert (Hcode : forall n i, nth_error wrapper n = Some i ->
    exists R : rmem -> Prop, iff1 Exec (prog (Zmod.add base (w32 (4 * Z.of_nat n))) [i] * R)%sep).
  { intros n i H. destruct (prog_nth base wrapper n i H) as (Rw & Hw).
    exists (prog p_funcs instrs * Rw * Rexec)%sep. unfold Exec. rewrite Hw. cancel. }
  assert (HXE : subset (footpr Exec) (of_list (getXAddrs initial))).
  { eapply footpr_iff; [|exact HX]. unfold Exec. rewrite Eimg. cancel. }
  assert (HM1 : (LowerPipeline.mem_available lo stack_hi * (prog p_funcs clean_instrs * Rdata * Rexec * eq mH))%sep
                  (getMem initial)) by ecancel_assumption.
  destruct HM1 as (ms & mr & Hsplit & (l & Hl) & Hrest).
  apply sep_emp_l in Hl. destruct Hl as (Hlen & Hl).
  rewrite Hsz in Hlen.
  assert (HM2 : (Exec * (bytes lo l * Rdata * eq mH))%sep (getMem initial)).
  { assert (H : (bytes lo l * (prog p_funcs clean_instrs * Rdata * Rexec * eq mH))%sep (getMem initial))
      by (exists ms, mr; split; [exact Hsplit|split; [exact Hl|exact Hrest] ]).
    rewrite (iff1ToEq Eimg) in H. unfold Exec. ecancel_assumption. }
  clear ms mr Hsplit Hl Hrest HM.
  assert (S0 : St base Exec t 0 (getRegs initial) (bytes lo l * Rdata * eq mH)%sep initial).
  { refine (conj _ (conj Hnpc (conj eq_refl (conj Hlog (conj HM2 (conj HXE Hvalid)))))).
    rewrite Hpc. unfold base. symmetry. apply Zmod.add_0_r. }
  (* appel : sauver [ra] *)
  eapply (st_addi base Exec t Hcode 0 2 2 (-4) stack_hi);
    [reflexivity|split; lia|split; lia|exact Hsp|exact S0|].
  intros m1 S1 T1.
  set (g1 := map.put (getRegs initial) 2 (Zmod.add stack_hi (w32 (-4)))) in *.
  assert (Esp : Zmod.add stack_hi (w32 (-4)) = Zmod.add lo (w32 596)) by (rewrite Ehi, add_add; reflexivity).
  set (l1 := firstn 596 l). set (l2 := skipn 596 l).
  assert (L1 : List.length l1 = 596%nat) by (unfold l1; rewrite length_firstn; lia).
  assert (L2 : List.length l2 = 4%nat) by (unfold l2; rewrite length_skipn; lia).
  set (vold := w32 (le_combine l2)).
  assert (Ev : le_split 4 (Zmod.unsigned vold) = l2).
  { unfold vold. rewrite bits.unsigned_of_Z_small.
    - rewrite <- L2. apply split_le_combine.
    - pose proof (le_combine_bound l2) as B. rewrite L2 in B. exact B. }
  set (slot := Zmod.add lo (w32 596)).
  assert (Eslot : Zmod.add (Zmod.add stack_hi (w32 (-4))) (w32 0) = slot)
    by (rewrite Esp; apply Zmod.add_0_r).
  eapply (st_sw base Exec t Hcode 1 2 1 0 (Zmod.add stack_hi (w32 (-4))) ret_addr vold g1
            _ (bytes lo l1 * Rdata * eq mH)%sep);
    [reflexivity|split; lia|split; lia|apply map.get_put_same| | |exact S1|].
  { unfold g1. rewrite map.get_put_diff by lia. exact Hra. }
  { rewrite Eslot, Ev. replace l with (l1 ++ l2) by apply firstn_skipn.
    rewrite (bytes_app lo l1 l2), L1. rewrite <- (bytes_at slot l2) by lia.
    change (Z.of_nat 596) with 596. fold slot. cancel. }
  rewrite Eslot. intros m2 S2 T2.
  (* appel : [jal] vers la fonction compilée *)
  destruct (Hcode 2%nat (IInstruction (Jal 1 (callee_pos - (clean_pos + 8)))) eq_refl) as (Rj & HRj).
  destruct S2 as (P2 & N2 & G2 & Lg2 & M2 & X2 & V2).
  rewrite <- P2 in HRj.
  eapply runsToNonDet.runsToStep.
  { eapply run_Jal with (Exec := Exec) (rd := 1) (jimm20 := callee_pos - (clean_pos + 8));
      [reflexivity|split; lia|exact N2|exact X2|exact HRj|exact M2|exact V2]. }
  cbv beta. intros m3 (G3 & Lg3 & M3 & X3 & P3 & N3 & _ & Tr3 & V3).
  set (ret := Zmod.add base (w32 12)).
  assert (Eret : getNextPc m2 = ret) by (rewrite N2, P2, add_add; reflexivity).
  assert (Ecallee : getPc m3 = Zmod.add p_funcs (w32 full_pos)).
  { rewrite P3, P2. unfold base. rewrite !add_add. reflexivity. }
  assert (T3 : getTrace m3 <> None).
  { rewrite Tr3. assert (T : getTrace m2 <> None) by (apply T2, T1; congruence).
    unfold final_trace. destruct (getTrace m2); [|congruence]. cbn. discriminate. }
  destruct (getTrace m3) as [kL3|] eqn:Ek3; [clear T3|congruence].
  set (g3 := map.put g1 1 ret).
  assert (Eg3 : RiscvMachine.getRegs (getMachine m3) = g3).
  { change (getRegs m3 = g3). rewrite G3, G2, Eret. reflexivity. }
  assert (Pa : Zmod.unsigned p_funcs mod 4 = 0).
  { assert (E : p_funcs = Zmod.add (getPc initial) (w32 (- clean_pos))).
    { rewrite Hpc, add_add. symmetry. apply Zmod.add_0_r. }
    rewrite E. apply aligned_add; [exact Hal|reflexivity]. }
  assert (Hreta : Zmod.unsigned ret mod 4 = 0).
  { unfold ret, base. rewrite add_add. apply aligned_add; [exact Pa|reflexivity]. }
  destruct (attest_measured_wiped_riscv p_funcs slot ret kH kL3) as (ft & Hcallee).
  eapply runsToNonDet.runsTo_trans.
  { eapply (Hcallee d buf ob out kp ws key klen adom dlen an nlen ah ao olen aimg ilen kb dm nc h0 ot img pre old obuf o0
              work ks R t mH lo
              (bytes slot (le_split 4 (Zmod.unsigned ret_addr)) * Rdata)%sep (prog base wrapper * Rexec)%sep m3);
      try eassumption.
    - assert (E : Zmod.sub slot lo = w32 596) by (unfold slot; ring).
      rewrite E. vm_compute. discriminate.
    - assert (E : Zmod.sub slot lo = w32 596) by (unfold slot; ring).
      rewrite E. reflexivity.
    - rewrite Eg3. apply map.get_put_same.
    - rewrite Eg3. unfold LowerPipeline.arg_regs_contain in *.
      change (List.firstn (List.length [d; buf; ob; out; kp; ws]) (reg_class.all reg_class.arg))
        with [10; 11; 12; 13; 14; 15] in *.
      unfold g3, g1. unfold map.getmany_of_list in *. cbn [List.map] in *.
      rewrite !map.get_put_diff by lia. exact Hargs.
    - congruence.
    - unfold LowerPipeline.machine_ok. rewrite M3, X3, Eg3.
      refine (conj _ (conj _ (conj _ (conj N3 (conj _ (conj _ V3)))))).
      + assert (Av : (Exec * (LowerPipeline.mem_available lo slot *
                        (bytes slot (le_split 4 (Zmod.unsigned ret_addr)) * Rdata * eq mH)))%sep (getMem m2)).
        { rewrite <- (iff1ToEq (bytes_at slot (le_split 4 (Zmod.unsigned ret_addr)) ltac:(rewrite length_le_split; lia))) in M2.
          assert (Ha : iff1 (bytes lo l1 * emp (Z.of_nat (List.length l1) = Zmod.unsigned (Zmod.sub slot lo)))%sep
                          (bytes lo l1 : rmem -> Prop)).
          { assert (E : Zmod.sub slot lo = w32 596) by (unfold slot; ring).
            rewrite E, L1. intros mm. rewrite sep_emp_r. split; [intros [? _]; assumption|].
            intros; split; [assumption|reflexivity]. }
          rewrite <- (iff1ToEq Ha) in M2.
          assert (Ex1 : (Exec * ((bytes lo l1 * emp (Z.of_nat (List.length l1) = Zmod.unsigned (Zmod.sub slot lo)))
                          * (bytes slot (le_split 4 (Zmod.unsigned ret_addr)) * Rdata * eq mH)))%sep (getMem m2))
            by ecancel_assumption.
          destruct Ex1 as (mx & my & Sxy & Hx & (ma & mb & Sab & Hav & Hb)).
          exists mx, my. split; [exact Sxy|]. split; [exact Hx|]. exists ma, mb. split; [exact Sab|].
          split; [|exact Hb]. exists l1.
          assert (C : (emp (Z.of_nat (List.length l1) = Zmod.unsigned (Zmod.sub slot lo)) * bytes lo l1)%sep ma)
            by ecancel_assumption.
          exact C. }
        unfold Exec in Av. ecancel_assumption.
      + exact X2.
      + rewrite Ecallee. apply aligned_add; [exact Pa|reflexivity].
      + unfold g3, g1. intros r Hr. rewrite !map.get_put_dec.
        destruct (Z.eqb 1 r); [eauto|]. destruct (Z.eqb 2 r); [eauto|]. exact (Hregs r Hr).
      + unfold g3, g1. rewrite map.get_put_diff by (unfold RegisterNames.sp; lia). unfold RegisterNames.sp. rewrite map.get_put_same, Esp. reflexivity. }
  cbv beta. intros m4 (mH' & len & kH' & Ha & HmH' & Hlenm & Lg4 & _ & Hod & P4 & (HM4 & HX4 & _ & N4 & Hr4 & Hsp4 & V4)).
  rewrite Eg3 in Hod.
  (* retour de l'appel : recharger [ra] *)
  assert (S3 : St base Exec t 3 (getRegs m4)
                 (LowerPipeline.mem_available lo slot *
                  (bytes slot (le_split 4 (Zmod.unsigned ret_addr)) * Rdata) * eq mH')%sep m4).
  { refine (conj _ (conj N4 (conj eq_refl (conj Lg4 (conj _ (conj HX4 V4)))))).
    - exact P4.
    - unfold Exec. ecancel_assumption. }
  destruct S3 as (B1 & B2 & B3 & B4 & HM5 & B6).
  assert (HM6 : (LowerPipeline.mem_available lo slot *
                 (Exec * (bytes slot (le_split 4 (Zmod.unsigned ret_addr)) * Rdata * eq mH')))%sep (getMem m4))
    by ecancel_assumption.
  destruct HM6 as (ms & mr & Hsplit & (l3 & Hl3) & Hrest).
  apply sep_emp_l in Hl3. destruct Hl3 as (Hlen3 & Hl3).
  assert (L3 : List.length l3 = 596%nat).
  { assert (E : Zmod.sub slot lo = w32 596) by (unfold slot; ring).
    rewrite E in Hlen3. change (Zmod.unsigned (w32 596)) with 596 in Hlen3. lia. }
  set (full := l3 ++ le_split 4 (Zmod.unsigned ret_addr)).
  assert (Lfull : List.length full = (4 * 150)%nat).
  { unfold full. rewrite length_app, length_le_split. lia. }
  set (D4 := (bytes lo full * Rdata * eq mH')%sep).
  assert (S3 : St base Exec t 3 (getRegs m4) D4 m4).
  { refine (conj B1 (conj B2 (conj B3 (conj B4 (conj _ B6))))).
    assert (H : (bytes lo l3 * (Exec * (bytes slot (le_split 4 (Zmod.unsigned ret_addr)) * Rdata * eq mH')))%sep
                  (getMem m4)) by (exists ms, mr; split; [exact Hsplit|split; [exact Hl3|exact Hrest] ]).
    assert (E : iff1 (bytes lo (l3 ++ le_split 4 (Zmod.unsigned ret_addr)))
                  (bytes lo l3 * bytes slot (le_split 4 (Zmod.unsigned ret_addr)) : rmem -> Prop)%sep).
    { rewrite (bytes_app lo l3), L3. reflexivity. }
    unfold D4, full. rewrite (iff1ToEq E). ecancel_assumption. }
  clear ms mr Hsplit Hl3 Hrest HM5.
  eapply (st_lw base Exec t Hcode 3 1 2 0 slot ret_addr (getRegs m4) D4 (bytes lo l3 * Rdata * eq mH')%sep);
    [reflexivity|split; lia|split; lia|exact Hsp4| |exact S3|].
  { unfold D4, full. replace (Zmod.add slot (w32 0)) with slot by (symmetry; apply Zmod.add_0_r).
    rewrite (bytes_app lo l3), L3. change (Z.of_nat 596) with 596. fold slot.
    rewrite <- (bytes_at slot (le_split 4 (Zmod.unsigned ret_addr))) by (rewrite length_le_split; lia). cancel. }
  intros m5 S4.
  eapply (st_addi base Exec t Hcode 4 2 2 4 slot);
    [reflexivity|split; lia|split; lia| |exact S4|].
  { rewrite map.get_put_diff by lia. exact Hsp4. }
  intros m6 S5 _.
  assert (Ehi' : Zmod.add slot (w32 4) = Zmod.add lo (w32 600)) by (unfold slot; rewrite add_add; reflexivity).
  rewrite Ehi' in S5.
  set (g5 := map.put (map.put (getRegs m4) 1 ret_addr) 2 (Zmod.add lo (w32 600))) in *.
  (* la pile *)
  eapply (stack_loop base Exec t Hcode 150 stack_code lo g5 (Rdata * eq mH')%sep).
  3: instantiate (1 := 0%nat); instantiate (1 := 150%nat); reflexivity.
  1: apply map.get_put_same.
  2: exact Lfull.
  2: { destruct S5 as (C1 & C2 & C3 & C4 & C5 & C6). refine (conj C1 (conj C2 (conj C3 (conj C4 (conj _ C6))))).
       unfold D4 in C5. change (repeat Byte.x00 (4 * 0)) with (@nil byte). cbn [array]. ecancel_assumption. }
  intros m7 S6. change (4 * 150)%nat with 600%nat in S6.
  (* les registres *)
  eapply (regs_loop base Exec t Hcode _ _ scrubbed 155 g5 m7 regs_code).
  { repeat (constructor; [split; lia|]). constructor. }
  { exact S6. }
  intros m8 (C1 & C2 & C3 & C4 & C5 & C6 & C7).
  set (g8 := zero_regs scrubbed g5) in *.
  change (155 + List.length scrubbed)%nat with 169%nat in C1.
  (* le retour *)
  destruct (Hcode 169%nat (IInstruction (Jalr 0 1 0)) eq_refl) as (Rr & HRr).
  rewrite <- C1 in HRr.
  assert (Hra8 : map.get g8 1 = Some ret_addr).
  { unfold g8. rewrite get_zero_regs. change (existsb (Z.eqb 1) scrubbed) with false. cbv iota.
    unfold g5. rewrite map.get_put_diff by lia. apply map.get_put_same. }
  eapply runsToNonDet.runsToStep.
  { eapply run_Jalr0 with (Exec := Exec) (rs1 := 1) (oimm12 := 0) (dest := ret_addr);
      [reflexivity|exact Hraa|split; lia|rewrite C3; exact Hra8|exact C2|exact C6|exact HRr|exact C5|exact C7]. }
  cbv beta. intros mf (F1 & F2 & F3 & F4 & F5 & F6 & _ & _ & F7).
  apply runsToNonDet.runsToDone.
  assert (Epc : getPc mf = ret_addr) by (rewrite F5; apply Zmod.add_0_r).
  assert (Hfinal : (prog p_funcs clean_instrs * bytes lo (repeat Byte.x00 600) * Rdata * Rexec * eq mH')%sep (getMem mf)).
  { rewrite F3, (iff1ToEq Eimg). unfold Exec in C5. ecancel_assumption. }
  assert (Eg : getRegs mf = g8) by congruence.
  assert (G : forall r, 0 < r < 32 ->
     (r = 10 -> map.get g8 r = Some len) /\
     (r = 1 -> map.get g8 r = Some ret_addr) /\
     (r = 2 -> map.get g8 r = Some stack_hi) /\
     (reg_class.caller_saved r -> r <> 1 -> r <> 10 -> map.get g8 r = Some (w32 0)) /\
     (~ reg_class.caller_saved r -> map.get g8 r = map.get (getRegs initial) r)).
  { intros r Hr. refine (conj _ (conj _ (conj _ (conj _ _)))).
    - intros ->. unfold g8. rewrite get_zero_regs. change (existsb (Z.eqb 10) scrubbed) with false. cbv iota.
      unfold g5. rewrite !map.get_put_diff by lia.
      unfold LowerPipeline.arg_regs_contain in Ha.
      change (List.firstn (List.length [len]) (reg_class.all reg_class.arg)) with [10] in Ha.
      unfold map.getmany_of_list in Ha. cbn [List.map List.option_all] in Ha.
      destruct (map.get (getRegs m4) 10); [congruence|discriminate].
    - intros ->. exact Hra8.
    - intros ->. unfold g8. rewrite get_zero_regs. change (existsb (Z.eqb 2) scrubbed) with false. cbv iota.
      unfold g5. rewrite map.get_put_same, Ehi. reflexivity.
    - intros Hc H1 H10. unfold g8. rewrite get_zero_regs.
      destruct (scrub_complete r Hr Hc) as [E|[E|E] ]; [contradiction|contradiction|]. rewrite E. reflexivity.
    - intros Hc. unfold g8. rewrite get_zero_regs.
      destruct (existsb (Z.eqb r) scrubbed) eqn:E; [apply scrub_sound in E; tauto|].
      unfold g5. rewrite !map.get_put_dec.
      destruct (Z.eqb_spec 2 r) as [<-|N2']; [transitivity (Some stack_hi); [rewrite Ehi; reflexivity|symmetry; exact Hsp]|].
      destruct (Z.eqb_spec 1 r) as [<-|N1]; [elim Hc; exact I|].
      destruct (Hod r) as [C|C]; [elim Hc; exact C|].
      rewrite <- C. unfold g3, g1. rewrite !map.get_put_diff by congruence. reflexivity. }
  exists mH', len.
  refine (conj Hfinal (conj HmH' (conj Hlenm (conj _ (conj Epc (conj _ _)))))).
  { rewrite Eg. exact G. }
  { congruence. }
  unfold LowerPipeline.machine_ok. refine (conj _ (conj _ (conj _ (conj F6 (conj _ (conj _ F7)))))).
  - assert (Av : (bytes lo (repeat Byte.x00 600) * (prog p_funcs clean_instrs * Rdata * Rexec * eq mH'))%sep (getMem mf))
      by ecancel_assumption.
    destruct Av as (ma & mb & Sab & Hb & Hrest).
    assert (A : (LowerPipeline.mem_available lo stack_hi * (prog p_funcs clean_instrs * Rdata * Rexec * eq mH'))%sep
                  (getMem mf)).
    { exists ma, mb. split; [exact Sab|]. split; [|exact Hrest]. exists (repeat Byte.x00 600).
      apply sep_emp_l. split; [rewrite Hsz, repeat_length; reflexivity|exact Hb]. }
    ecancel_assumption.
  - rewrite F4. eapply footpr_iff; [|exact C6]. unfold Exec. rewrite Eimg. cancel.
  - rewrite Epc. exact Hraa.
  - rewrite Eg. intros r Hr. unfold g8. rewrite get_zero_regs.
    destruct (existsb (Z.eqb r) scrubbed); [eauto|]. unfold g5. rewrite !map.get_put_dec.
    destruct (Z.eqb 2 r); [eauto|]. destruct (Z.eqb 1 r); [eauto|]. exact (Hr4 r Hr).
  - rewrite Eg. destruct (G 2 ltac:(lia)) as (_ & _ & H & _). auto.
Qed.

Print Assumptions attest_clean_riscv.
Check attest_clean_riscv.
