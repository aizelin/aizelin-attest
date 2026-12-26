(** Le code machine RV32IM d'[attest_any_key] ([AnyKeySize.instrs]) satisfait sa spécification, sur la machine
    de riscv-coq, par le théorème de correction du compilateur de bedrock2 ([compiler_correct_wp]). *)
From Stdlib Require Import ZArith List String Lia.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline compiler.util.Common.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.MetricRiscvMachine riscv.Spec.LeakageOfInstr.
Require Import compiler.MemoryLayout compiler.StringNameGen compiler.MMIO bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface coqutil.Map.SortedList coqutil.Map.SortedListZ coqutil.Map.SortedListWord.
Require Import coqutil.Tactics.fwd coqutil.Byte.
Require Import bedrock2.Syntax bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.MetricLeakageSemantics.
Require Import bedrock2.LeakageWeakestPrecondition bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars.
Require Import bedrock2.MetricLogging.
Require bedrock2.SemanticsRelations.
Require compiler.FlatToRiscvCommon compiler.LowerPipeline.
From AizelinSB Require Import Sha512Mem Sha512Sched.
From AizelinSB Require Sha512.
From Attest Require Encodage.
From AizelinHmac Require Import HmacMain ReportClosed WipeMain AnyKeyMain AnyKeyClosed AnyKeySize.
Import ListNotations.
Open Scope Z_scope. Open Scope string_scope. Open Scope list_scope.

Local Existing Instance coqutil.Map.SortedListString.map.
Local Existing Instance coqutil.Map.SortedListString.ok.
Local Existing Instance ReportClosed.mem32.
Local Existing Instance ReportClosed.mem32_ok.
Local Instance localsL32 : map.map Z (bits 32) := SortedListZ.map (bits 32).
Local Instance localsL32_ok : map.ok localsL32 := SortedListZ.ok _.
Local Instance RV32I_bitwidth : FlatToRiscvCommon.bitwidth_iset 32 RV32IM := eq_refl.
Local Notation arr := (array ptsto (bits.of_Z 32 1)).
Module EN := Attest.Encodage.

(** Adresse relative de la fonction dans l'image. *)
Definition any_pos : Z :=
  Eval vm_compute in match map.get (map.of_list finfo) "attest_any_key" with Some z => z | None => 0 end.
Lemma any_pos_ok : map.get (map.of_list finfo) "attest_any_key" = Some any_pos.
Proof. vm_compute. reflexivity. Qed.

Lemma valid_any : valid_src_funs fs_any = true.
Proof. vm_compute. reflexivity. Qed.

Lemma nodup_any : NoDup (List.map fst fs_any).
Proof. repeat (constructor; [cbn; intuition discriminate|]). constructor. Qed.

Theorem attest_any_key_riscv (p_funcs stack_hi ret_addr : bits 32) (kH : list leakage_event) (kL : list LeakageEvent) :
  exists finalTrace : list leakage_event -> list LeakageEvent,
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
  (* la machine : pile de [stack_words] mots, appel d'[attest_any_key] *)
  stack_words <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) / SeparationLogic.bytes_per_word (width:=32) ->
  Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod SeparationLogic.bytes_per_word (width:=32) = 0 ->
  getPc initial = Zmod.add p_funcs (bits.of_Z 32 any_pos) ->
  map.get (getRegs initial) RegisterNames.ra = Some ret_addr ->
  Zmod.unsigned ret_addr mod 4 = 0 ->
  LowerPipeline.arg_regs_contain (getRegs initial) [d; buf; ob; out; kp; ws; hk] ->
  getLog initial = t ->
  getTrace initial = Some kL ->
  LowerPipeline.machine_ok p_funcs stack_lo stack_hi instrs mH Rdata Rexec initial ->
  FlatToRiscvCommon.runsTo initial (fun final : MetricRiscvMachine =>
    exists (mH' : ReportClosed.mem32) (len : bits 32) kH',
      LowerPipeline.arg_regs_contain (getRegs final) [len] /\
      (array scalar (bits.of_Z 32 4) d [key; klen; adom; dlen; an; nlen; ah; ao; olen; aimg; ilen] * arr key kb * arr adom dm *
       arr an nc * arr ah (EN.SHA512 img) * arr ao ot * arr aimg img *
       arr buf (zeros (128 + List.length (EN.message dm nc (EN.SHA512 img) ot))) * arr ob (zeros 192) *
       arr out (EN.HMAC kb (EN.message dm nc (EN.SHA512 img) ot)) * parr kp ks * arr ws (zeros 1024) * arr hk (zeros 64) * R)%sep mH' /\
      Zmod.unsigned len = Z.of_nat (List.length (EN.message dm nc (EN.SHA512 img) ot)) /\
      getLog final = t /\ getTrace final = Some (finalTrace kH') /\
      map.only_differ (getRegs initial) reg_class.caller_saved (getRegs final) /\
      getPc final = ret_addr /\
      LowerPipeline.machine_ok p_funcs stack_lo stack_hi instrs mH' Rdata Rexec final).
Proof.
  edestruct (@compiler_correct_wp _ _ ReportClosed.mem32 _ leakage_ext_spec _ _ leakage_ext_spec_ok _ _ _ _ _ _ _
    RV32IM _ compile_ext_call leak_ext_call compile_ext_call_correct ltac:(reflexivity) fs_any instrs finfo
    stack_words "attest_any_key" p_funcs stack_hi ret_addr any_pos valid_any compile_any kH kL)
    as (f_ & pick_sp_ & H).
  exists f_. intros.
  eapply runsToNonDet.runsTo_weaken.
  1: eapply H with (mcH := EmptyMetricLog) (post := fun _ t' m' rets _ =>
       exists len : bits 32, rets = [len] /\ t' = t /\
         (array scalar (bits.of_Z 32 4) d [key; klen; adom; dlen; an; nlen; ah; ao; olen; aimg; ilen] * arr key kb * arr adom dm *
          arr an nc * arr ah (EN.SHA512 img) * arr ao ot * arr aimg img *
          arr buf (zeros (128 + List.length (EN.message dm nc (EN.SHA512 img) ot))) * arr ob (zeros 192) *
          arr out (EN.HMAC kb (EN.message dm nc (EN.SHA512 img) ot)) * parr kp ks * arr ws (zeros 1024) * arr hk (zeros 64) * R)%sep m' /\
         Zmod.unsigned len = Z.of_nat (List.length (EN.message dm nc (EN.SHA512 img) ot))).
  { exact nodup_any. }
  { eapply SemanticsRelations.metricleakage_to_leakage_call.
    eapply LeakageSemantics.weaken_call.
    - apply (@attest_any_key_closed pick_sp_ d buf ob out kp ws hk key klen adom dlen an nlen ah ao olen aimg ilen
               kb dm nc h0 ot img pre old obuf o0 work hk0 ks R kH t mH).
      repeat match goal with |- _ /\ _ => split end; eassumption.
    - cbv beta. intros k' t' m' rets (len & Hr & HT & _ & HM & Hl). exists len. auto. }
  { exact any_pos_ok. }
  all: try eassumption.
  { reflexivity. }
  cbv beta. intros final (kH' & mH' & retvals & Ha & (mcH' & _ & (len & -> & Ht & HM & Hl)) & Htr & Hd & Hpc & Hm).
  exists mH', len, kH'.
  exact (conj Ha (conj HM (conj Hl (conj Ht (conj Htr (conj Hd (conj Hpc Hm))))))).

Qed.

Print Assumptions valid_any.
Print Assumptions attest_any_key_riscv.
