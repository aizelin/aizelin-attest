(** L'enveloppe d'AnyCleanCode.v sur la machine de riscv-coq : appel d'[attest_any_key] (clé de toute longueur), puis
    pile et registres de travail mis à zéro, puis retour. La pile donnée fait exactement [any_frame_bytes] octets (une
    pile plus grande irait dans [Rdata], donc prouvée intacte). La trace de fuite n'est pas dans la conclusion.
    Les pas de machine et les lemmes d'adresses viennent de CleanRiscv.v. *)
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
From AizelinHmac Require Import HmacMain ReportClosed WipeMain AnyKeyMain AnyKeyClosed AnyKeySize AnyKeyRiscv CleanCode CleanRiscv AnyCleanCode.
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

Lemma any_stack_code (j : nat) : (j < 171)%nat ->
  nth_error any_wrapper (5 + j) = Some (IInstruction (Sw 2 0 (-4 * Z.of_nat (S j)))).
Proof.
  intros H. unfold any_wrapper. rewrite nth_error_app2 by (cbn; lia).
  replace (5 + j - List.length any_wrap_call)%nat with j by (cbn; lia).
  rewrite nth_error_app1 by (unfold any_wrap_stack; rewrite length_map, length_seq; lia).
  unfold any_wrap_stack. rewrite nth_error_map, nth_error_seq.
  replace (j <? 171)%nat with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity.
Qed.

Lemma any_regs_code i r : nth_error scrubbed i = Some r ->
  nth_error any_wrapper (176 + i) = Some (IInstruction (Addi r 0 0)).
Proof.
  intros H. assert (Hi : (i < List.length scrubbed)%nat) by (apply nth_error_Some; congruence).
  unfold any_wrapper. rewrite nth_error_app2 by (cbn; lia).
  change (List.length any_wrap_call) with 5%nat.
  rewrite nth_error_app2 by (change (List.length any_wrap_stack) with 171%nat; lia).
  change (List.length any_wrap_stack) with 171%nat.
  replace (176 + i - 5 - 171)%nat with i by lia.
  rewrite nth_error_app1 by (unfold wrap_regs; rewrite length_map; exact Hi).
  unfold wrap_regs. rewrite nth_error_map, H. reflexivity.
Qed.

(** ---- le théorème ---- *)

Theorem attest_any_key_clean_riscv (p_funcs stack_hi ret_addr : bits 32) (kH : list leakage_event) (kL : list LeakageEvent) :
  forall (d buf ob out kp ws hk key klen adom dlen an nlen ah ao olen aimg ilen : bits 32)
    (kb dm nc h0 ot img pre old obuf o0 work hk0 : list Init.Byte.byte) (ks : list (bits 32 * bits 32))
    (R : ReportClosed.mem32 -> Prop) t mH (stack_lo : bits 32) (Rdata Rexec : ReportClosed.mem32 -> Prop)
    (initial : MetricRiscvMachine),
  (* les prémisses du contrat source *)
  (array scalar (bits.of_Z 32 4) d [key; klen; adom; dlen; an; nlen; ah; ao; olen; aimg; ilen] * arr key kb * arr adom dm *
   arr an nc * arr ah h0 * arr ao ot * arr aimg img * arr buf (pre ++ old) * arr ob obuf * arr out o0 * parr kp ks * arr ws work *
   arr hk hk0 * R)%sep mH ->
  Zmod.unsigned klen = Z.of_nat (List.length kb) -> Zmod.unsigned dlen = Z.of_nat (List.length dm) ->
  Zmod.unsigned nlen = Z.of_nat (List.length nc) -> Zmod.unsigned olen = Z.of_nat (List.length ot) ->
  Zmod.unsigned ilen = Z.of_nat (List.length img) ->
  List.length h0 = 64%nat -> List.length pre = 128%nat ->
  List.length old = (96 + List.length dm + List.length nc + List.length ot)%nat ->
  128 + Z.of_nat (List.length old) < 2 ^ 32 -> List.length obuf = 192%nat -> List.length o0 = 64%nat ->
  List.length work = 1024%nat -> List.length ks = 80%nat -> vals ks = AizelinSB.Sha512.K -> List.length hk0 = 64%nat ->
  (* la machine : pile d'exactement [any_frame_bytes] octets, appel de l'enveloppe *)
  Zmod.unsigned (Zmod.sub stack_hi stack_lo) = any_frame_bytes ->
  getPc initial = Zmod.add p_funcs (bits.of_Z 32 any_clean_pos) ->
  map.get (getRegs initial) RegisterNames.ra = Some ret_addr ->
  Zmod.unsigned ret_addr mod 4 = 0 ->
  LowerPipeline.arg_regs_contain (getRegs initial) [d; buf; ob; out; kp; ws; hk] ->
  getLog initial = t ->
  getTrace initial = Some kL ->
  LowerPipeline.machine_ok p_funcs stack_lo stack_hi any_clean_instrs mH Rdata Rexec initial ->
  FlatToRiscvCommon.runsTo initial (fun final : MetricRiscvMachine =>
    exists (mH' : ReportClosed.mem32) (len : bits 32),
      (compiler.SeparationLogic.program RV32IM p_funcs any_clean_instrs * arr stack_lo (repeat Byte.x00 684) *
       Rdata * Rexec * eq mH')%sep (getMem final) /\
      (array scalar (bits.of_Z 32 4) d [key; klen; adom; dlen; an; nlen; ah; ao; olen; aimg; ilen] * arr key kb * arr adom dm *
       arr an nc * arr ah (EN.SHA512 img) * arr ao ot * arr aimg img *
       arr buf (zeros (128 + List.length (EN.message dm nc (EN.SHA512 img) ot))) * arr ob (zeros 192) *
       arr out (EN.HMAC kb (EN.message dm nc (EN.SHA512 img) ot)) * parr kp ks * arr ws (zeros 1024) * arr hk (zeros 64) * R)%sep mH' /\
      Zmod.unsigned len = Z.of_nat (List.length (EN.message dm nc (EN.SHA512 img) ot)) /\
      (forall r, 0 < r < 32 ->
         (r = 10 -> map.get (getRegs final) r = Some len) /\
         (r = 1 -> map.get (getRegs final) r = Some ret_addr) /\
         (r = 2 -> map.get (getRegs final) r = Some stack_hi) /\
         (reg_class.caller_saved r -> r <> 1 -> r <> 10 -> map.get (getRegs final) r = Some (bits.of_Z 32 0)) /\
         (~ reg_class.caller_saved r -> map.get (getRegs final) r = map.get (getRegs initial) r)) /\
      getPc final = ret_addr /\
      getLog final = t /\
      LowerPipeline.machine_ok p_funcs stack_lo stack_hi any_clean_instrs mH' Rdata Rexec final).
Proof.
  intros d buf ob out kp ws hk key klen adom dlen an nlen ah ao olen aimg ilen kb dm nc h0 ot img pre old obuf o0 work hk0 ks
    R t mH lo Rdata Rexec initial HmH Hk1 Hk2 Hk3 Hk4 Hk5 Hk7 Hk8 Hk9 Hk10 Hk11 Hk12 Hk13 Hk14 Hk15 Hk16
    Hsz Hpc Hra Hraa Hargs Hlog Htrace (HM & HX & Hal & Hnpc & Hregs & Hsp & Hvalid).
  change any_frame_bytes with 684 in Hsz.
  assert (Ehi : stack_hi = Zmod.add lo (w32 684)).
  { rewrite <- Hsz, Zmod.of_Z_unsigned. ring. }
  set (base := Zmod.add p_funcs (w32 any_clean_pos)).
  set (Exec := (prog p_funcs AnyKeySize.instrs * (prog base any_wrapper * Rexec))%sep).
  assert (Eimg : iff1 (prog p_funcs any_clean_instrs) (prog p_funcs AnyKeySize.instrs * prog base any_wrapper : rmem -> Prop)%sep).
  { unfold any_clean_instrs, compiler.SeparationLogic.program. rewrite array_append. unfold base.
    replace (Zmod.add p_funcs (w32 (Zmod.unsigned (w32 4) * Z.of_nat (List.length AnyKeySize.instrs))))
      with (Zmod.add p_funcs (w32 any_clean_pos))
      by (do 2 f_equal; rewrite bits.unsigned_of_Z_small by lia; symmetry; apply any_clean_pos_ok).
    reflexivity. }
  assert (Hcode : forall n i, nth_error any_wrapper n = Some i ->
    exists R : rmem -> Prop, iff1 Exec (prog (Zmod.add base (w32 (4 * Z.of_nat n))) [i] * R)%sep).
  { intros n i H. destruct (prog_nth base any_wrapper n i H) as (Rw & Hw).
    exists (prog p_funcs AnyKeySize.instrs * Rw * Rexec)%sep. unfold Exec. rewrite Hw. cancel. }
  assert (HXE : subset (footpr Exec) (of_list (getXAddrs initial))).
  { eapply footpr_iff; [|exact HX]. unfold Exec. rewrite Eimg. cancel. }
  assert (HM1 : (LowerPipeline.mem_available lo stack_hi * (prog p_funcs any_clean_instrs * Rdata * Rexec * eq mH))%sep
                  (getMem initial)) by ecancel_assumption.
  destruct HM1 as (ms & mr & Hsplit & (l & Hl) & Hrest).
  apply sep_emp_l in Hl. destruct Hl as (Hlen & Hl).
  rewrite Hsz in Hlen.
  assert (HM2 : (Exec * (bytes lo l * Rdata * eq mH))%sep (getMem initial)).
  { assert (H : (bytes lo l * (prog p_funcs any_clean_instrs * Rdata * Rexec * eq mH))%sep (getMem initial))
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
  assert (Esp : Zmod.add stack_hi (w32 (-4)) = Zmod.add lo (w32 680)) by (rewrite Ehi, add_add; reflexivity).
  set (l1 := firstn 680 l). set (l2 := skipn 680 l).
  assert (L1 : List.length l1 = 680%nat) by (unfold l1; rewrite length_firstn; lia).
  assert (L2 : List.length l2 = 4%nat) by (unfold l2; rewrite length_skipn; lia).
  set (vold := w32 (le_combine l2)).
  assert (Ev : le_split 4 (Zmod.unsigned vold) = l2).
  { unfold vold. rewrite bits.unsigned_of_Z_small.
    - rewrite <- L2. apply split_le_combine.
    - pose proof (le_combine_bound l2) as B. rewrite L2 in B. exact B. }
  set (slot := Zmod.add lo (w32 680)).
  assert (Eslot : Zmod.add (Zmod.add stack_hi (w32 (-4))) (w32 0) = slot)
    by (rewrite Esp; apply Zmod.add_0_r).
  eapply (st_sw base Exec t Hcode 1 2 1 0 (Zmod.add stack_hi (w32 (-4))) ret_addr vold g1
            _ (bytes lo l1 * Rdata * eq mH)%sep);
    [reflexivity|split; lia|split; lia|apply map.get_put_same| | |exact S1|].
  { unfold g1. rewrite map.get_put_diff by lia. exact Hra. }
  { rewrite Eslot, Ev. replace l with (l1 ++ l2) by apply firstn_skipn.
    rewrite (bytes_app lo l1 l2), L1. rewrite <- (bytes_at slot l2) by lia.
    change (Z.of_nat 680) with 680. fold slot. cancel. }
  rewrite Eslot. intros m2 S2 T2.
  (* appel : [jal] vers la fonction compilée *)
  destruct (Hcode 2%nat (IInstruction (Jal 1 (any_callee_pos - (any_clean_pos + 8)))) eq_refl) as (Rj & HRj).
  destruct S2 as (P2 & N2 & G2 & Lg2 & M2 & X2 & V2).
  rewrite <- P2 in HRj.
  eapply runsToNonDet.runsToStep.
  { eapply run_Jal with (Exec := Exec) (rd := 1) (jimm20 := any_callee_pos - (any_clean_pos + 8));
      [reflexivity|split; lia|exact N2|exact X2|exact HRj|exact M2|exact V2]. }
  cbv beta. intros m3 (G3 & Lg3 & M3 & X3 & P3 & N3 & _ & Tr3 & V3).
  set (ret := Zmod.add base (w32 12)).
  assert (Eret : getNextPc m2 = ret) by (rewrite N2, P2, add_add; reflexivity).
  assert (Ecallee : getPc m3 = Zmod.add p_funcs (w32 any_pos)).
  { rewrite P3, P2. unfold base. rewrite !add_add. reflexivity. }
  assert (T3 : getTrace m3 <> None).
  { rewrite Tr3. assert (T : getTrace m2 <> None) by (apply T2, T1; congruence).
    unfold final_trace. destruct (getTrace m2); [|congruence]. cbn. discriminate. }
  destruct (getTrace m3) as [kL3|] eqn:Ek3; [clear T3|congruence].
  set (g3 := map.put g1 1 ret).
  assert (Eg3 : RiscvMachine.getRegs (getMachine m3) = g3).
  { change (getRegs m3 = g3). rewrite G3, G2, Eret. reflexivity. }
  assert (Eg3' : getRegs m3 = g3) by exact Eg3.
  assert (Pa : Zmod.unsigned p_funcs mod 4 = 0).
  { assert (E : p_funcs = Zmod.add (getPc initial) (w32 (- any_clean_pos))).
    { rewrite Hpc, add_add. symmetry. apply Zmod.add_0_r. }
    rewrite E. apply aligned_add; [exact Hal|reflexivity]. }
  assert (Hreta : Zmod.unsigned ret mod 4 = 0).
  { unfold ret, base. rewrite add_add. apply aligned_add; [exact Pa|reflexivity]. }
  destruct (attest_any_key_riscv p_funcs slot ret kH kL3) as (ft & Hcallee).
  eapply runsToNonDet.runsTo_trans.
  { eapply (Hcallee d buf ob out kp ws hk key klen adom dlen an nlen ah ao olen aimg ilen kb dm nc h0 ot img pre old obuf o0
              work hk0 ks R t mH lo
              (bytes slot (le_split 4 (Zmod.unsigned ret_addr)) * Rdata)%sep (prog base any_wrapper * Rexec)%sep m3);
      try eassumption.
    (* [attest_any_key_riscv] et CleanRiscv.v nomment chacun leur table des registres : la même, à déplier *)
    all: unfold AnyKeyRiscv.localsL32, FullRiscv.localsL32 in *.
    - assert (E : Zmod.sub slot lo = w32 680) by (unfold slot; ring).
      rewrite E. vm_compute. discriminate.
    - assert (E : Zmod.sub slot lo = w32 680) by (unfold slot; ring).
      rewrite E. reflexivity.
    - rewrite Eg3'. apply map.get_put_same.
    - rewrite Eg3'. unfold LowerPipeline.arg_regs_contain in *.
      change (List.firstn (List.length [d; buf; ob; out; kp; ws; hk]) (reg_class.all reg_class.arg))
        with [10; 11; 12; 13; 14; 15; 16] in *.
      unfold g3, g1. unfold map.getmany_of_list in *. cbn [List.map] in *.
      rewrite !map.get_put_diff by lia. exact Hargs.
    - first [congruence | exact (eq_trans Lg3 Lg2)].
    - unfold LowerPipeline.machine_ok. rewrite M3, X3, Eg3.
      refine (conj _ (conj _ (conj _ (conj N3 (conj _ (conj _ V3)))))).
      + assert (Av : (Exec * (LowerPipeline.mem_available lo slot *
                        (bytes slot (le_split 4 (Zmod.unsigned ret_addr)) * Rdata * eq mH)))%sep (getMem m2)).
        { rewrite <- (iff1ToEq (bytes_at slot (le_split 4 (Zmod.unsigned ret_addr)) ltac:(rewrite length_le_split; lia))) in M2.
          assert (Ha : iff1 (bytes lo l1 * emp (Z.of_nat (List.length l1) = Zmod.unsigned (Zmod.sub slot lo)))%sep
                          (bytes lo l1 : rmem -> Prop)).
          { assert (E : Zmod.sub slot lo = w32 680) by (unfold slot; ring).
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
  unfold AnyKeyRiscv.localsL32, FullRiscv.localsL32 in *.
  rewrite Eg3' in Hod.
  match type of HM4 with ?P _ => change (P (getMem m4)) in HM4 end.
  change (LowerPipeline.arg_regs_contain (getRegs m4) [len]) in Ha.
  change (map.only_differ g3 reg_class.caller_saved (getRegs m4)) in Hod.
  (* retour de l'appel : recharger [ra] *)
  assert (S3 : St base Exec t 3 (getRegs m4)
                 (LowerPipeline.mem_available lo slot *
                  (bytes slot (le_split 4 (Zmod.unsigned ret_addr)) * Rdata) * eq mH')%sep m4).
  { refine (conj _ (conj N4 (conj eq_refl (conj Lg4 (conj _ (conj HX4 V4)))))).
    - exact P4.
    - unfold Exec.
      match goal with |- ?Q ?mm => match type of HM4 with ?P _ =>
        let E := fresh "E" in
        assert (E : iff1 P Q); [|exact (proj1 (E _) HM4)] end end.
      cancel. }
  destruct S3 as (B1 & B2 & B3 & B4 & HM5 & B6).
  assert (HM6 : (LowerPipeline.mem_available lo slot *
                 (Exec * (bytes slot (le_split 4 (Zmod.unsigned ret_addr)) * Rdata * eq mH')))%sep (getMem m4))
    by ecancel_assumption.
  destruct HM6 as (ms & mr & Hsplit & (l3 & Hl3) & Hrest).
  apply sep_emp_l in Hl3. destruct Hl3 as (Hlen3 & Hl3).
  assert (L3 : List.length l3 = 680%nat).
  { assert (E : Zmod.sub slot lo = w32 680) by (unfold slot; ring).
    rewrite E in Hlen3. change (Zmod.unsigned (w32 680)) with 680 in Hlen3. lia. }
  set (full := l3 ++ le_split 4 (Zmod.unsigned ret_addr)).
  assert (Lfull : List.length full = (4 * 171)%nat).
  { unfold full. rewrite length_app, length_le_split. lia. }
  set (D4 := (bytes lo full * Rdata * eq mH')%sep).
  assert (S3 : St base Exec t 3 (getRegs m4) D4 m4).
  { refine (conj B1 (conj B2 (conj B3 (conj B4 (conj _ B6))))).
    assert (H : (bytes lo l3 * (Exec * (bytes slot (le_split 4 (Zmod.unsigned ret_addr)) * Rdata * eq mH')))%sep
                  (getMem m4)) by (exists ms, mr; split; [exact Hsplit|split; [exact Hl3|exact Hrest] ]).
    assert (E : iff1 (bytes lo (l3 ++ le_split 4 (Zmod.unsigned ret_addr)))
                  (bytes lo l3 * bytes slot (le_split 4 (Zmod.unsigned ret_addr)) : rmem -> Prop)%sep).
    { rewrite (bytes_app lo l3), L3. reflexivity. }
    unfold D4, full. rewrite (iff1ToEq E).
    match goal with |- ?Q ?mm => match type of H with ?P _ =>
      let F := fresh "F" in
      assert (F : iff1 P Q); [clear|exact (proj1 (F _) H)] end end.
    cancel. }
  clear ms mr Hsplit Hl3 Hrest HM5.
  eapply (st_lw base Exec t Hcode 3 1 2 0 slot ret_addr (getRegs m4) D4 (bytes lo l3 * Rdata * eq mH')%sep);
    [reflexivity|split; lia|split; lia|exact Hsp4| |exact S3|].
  { unfold D4, full. replace (Zmod.add slot (w32 0)) with slot by (symmetry; apply Zmod.add_0_r).
    rewrite (bytes_app lo l3), L3. change (Z.of_nat 680) with 680. fold slot.
    rewrite <- (bytes_at slot (le_split 4 (Zmod.unsigned ret_addr))) by (rewrite length_le_split; lia). cancel. }
  intros m5 S4.
  eapply (st_addi base Exec t Hcode 4 2 2 4 slot);
    [reflexivity|split; lia|split; lia| |exact S4|].
  { rewrite map.get_put_diff by lia. exact Hsp4. }
  intros m6 S5 _.
  assert (Ehi' : Zmod.add slot (w32 4) = Zmod.add lo (w32 684)) by (unfold slot; rewrite add_add; reflexivity).
  rewrite Ehi' in S5.
  set (g5 := map.put (map.put (getRegs m4) 1 ret_addr) 2 (Zmod.add lo (w32 684))) in *.
  (* la pile *)
  eapply (stack_loop base Exec t Hcode 171 any_stack_code lo g5 (Rdata * eq mH')%sep).
  3: instantiate (1 := 0%nat); instantiate (1 := 171%nat); reflexivity.
  1: apply map.get_put_same.
  2: exact Lfull.
  2: { destruct S5 as (C1 & C2 & C3 & C4 & C5 & C6). refine (conj C1 (conj C2 (conj C3 (conj C4 (conj _ C6))))).
       unfold D4 in C5. change (repeat Byte.x00 (4 * 0)) with (@nil byte). cbn [array]. ecancel_assumption. }
  intros m7 S6. change (4 * 171)%nat with 684%nat in S6.
  (* les registres *)
  eapply (regs_loop base Exec t Hcode _ _ scrubbed 176 g5 m7 any_regs_code).
  { repeat (constructor; [split; lia|]). constructor. }
  { exact S6. }
  intros m8 (C1 & C2 & C3 & C4 & C5 & C6 & C7).
  set (g8 := zero_regs scrubbed g5) in *.
  change (176 + List.length scrubbed)%nat with 190%nat in C1.
  (* le retour *)
  destruct (Hcode 190%nat (IInstruction (Jalr 0 1 0)) eq_refl) as (Rr & HRr).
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
  assert (Hfinal : (prog p_funcs any_clean_instrs * bytes lo (repeat Byte.x00 684) * Rdata * Rexec * eq mH')%sep (getMem mf)).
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
      change (match map.get (getRegs m4) 10 with Some v => Some [v] | None => None end = Some [len]) in Ha.
      assert (K : map.get (getRegs m4) 10 = Some len)
        by (destruct (map.get (getRegs m4) 10) as [v|]; [injection Ha as Ha; rewrite Ha; reflexivity|discriminate Ha]).
      exact K.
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
      transitivity (map.get g3 r); [symmetry; exact C|]. unfold g3, g1. rewrite !map.get_put_diff by congruence. reflexivity. }
  exists mH', len.
  refine (conj Hfinal (conj HmH' (conj Hlenm (conj _ (conj Epc (conj _ _)))))).
  { rewrite <- Eg in G. exact G. }
  { exact (eq_trans F2 C4). }
  unfold LowerPipeline.machine_ok. refine (conj _ (conj _ (conj _ (conj F6 (conj _ (conj _ F7)))))).
  - assert (Av : (bytes lo (repeat Byte.x00 684) * (prog p_funcs any_clean_instrs * Rdata * Rexec * eq mH'))%sep (getMem mf))
      by ecancel_assumption.
    destruct Av as (ma & mb & Sab & Hb & Hrest).
    assert (A : (LowerPipeline.mem_available lo stack_hi * (prog p_funcs any_clean_instrs * Rdata * Rexec * eq mH'))%sep
                  (getMem mf)).
    { exists ma, mb. split; [exact Sab|]. split; [|exact Hrest]. exists (repeat Byte.x00 684).
      apply sep_emp_l. split; [rewrite Hsz, repeat_length; reflexivity|exact Hb]. }
    match goal with |- ?Q ?mm => match type of A with ?P _ =>
      let F := fresh "F" in
      assert (F : iff1 P Q); [clear|exact (proj1 (F _) A)] end end.
    cancel.
  - assert (K : subset (footpr (prog p_funcs any_clean_instrs * Rexec)%sep) (of_list (getXAddrs mf))).
    { rewrite F4. eapply footpr_iff; [|exact C6]. unfold Exec. rewrite Eimg. cancel. }
    exact K.
  - assert (K : Zmod.unsigned (getPc mf) mod 4 = 0) by (rewrite Epc; exact Hraa).
    exact K.
  - assert (K : forall r, 0 < r < 32 -> exists v, map.get g8 r = Some v).
    { intros r Hr. unfold g8. rewrite get_zero_regs.
      destruct (existsb (Z.eqb r) scrubbed); [eauto|]. unfold g5. rewrite !map.get_put_dec.
      destruct (Z.eqb 2 r); [eauto|]. destruct (Z.eqb 1 r); [eauto|]. exact (Hr4 r Hr). }
    rewrite <- Eg in K. exact K.
  - assert (K : map.get g8 2 = Some stack_hi).
    { unfold g8. rewrite get_zero_regs. change (existsb (Z.eqb 2) scrubbed) with false. cbv iota.
      unfold g5. rewrite map.get_put_same, Ehi. reflexivity. }
    rewrite <- Eg in K. exact K.
Qed.

Print Assumptions attest_any_key_clean_riscv.
Check attest_any_key_clean_riscv.
