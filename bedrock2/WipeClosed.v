(** [attest_report_wiped_ok] fermé sur la table concrète des fonctions, puis témoins : mémoire concrète dont les
    zones de travail sont non nulles avant l'appel. *)
From Stdlib Require Import ZArith List String Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Map.Interface.
Require Import bedrock2.Syntax bedrock2.Semantics bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars.
Require Import bedrock2.LeakageSemantics bedrock2.LeakageWeakestPrecondition bedrock2.FE310CSemantics.
Require Import coqutil.Map.SortedListWord coqutil.Map.SortedListString coqutil.Macros.WithBaseName.
From AizelinSB Require Import Sha512Code Sha512Mem Sha512Sched Sha512Main DiceMain.
From AizelinSB Require Sha512 Sha512Prims Sha512Block Sha512Steps Sha512Round Sha512Fold Sha512Compress Sha512Tail.
From Attest Require Sha512 Hmac Encodage Instance.
From AizelinHmac Require Import HmacCode HmacMain HmacClosed ReportCode ReportMain ReportClosed WipeCode WipeMain.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Local Existing Instance coqutil.Map.SortedListString.map.
Local Existing Instance coqutil.Map.SortedListString.ok.
(* Les instances de [ReportClosed] : [ecancel] ne les confond pas avec des copies. *)
Local Existing Instance ReportClosed.mem32.
Local Existing Instance ReportClosed.mem32_ok.
Local Notation arr := (array ptsto (bits.of_Z 32 1)).

Definition fs_wiped : list (string * Syntax.func) := fs_report ++ &[,wipe_byte; wipe; attest_report_wiped].
Definition FW := map.of_list fs_wiped.

Ltac get := unfold FW; vm_compute; reflexivity.

(* Quelconque : le th�or�me du compilateur choisit sa propre fonction de choix de pile. *)
Section Closed.
Context {pick_sp : PickSp}.

Lemma w_add64 : Sha512Prims.spec_of_add64 FW. Proof. refine (Sha512Prims.add64_ok FW _); get. Qed.
Lemma w_bsig0 : Sha512Prims.spec_of_bsig0 FW. Proof. refine (Sha512Prims.bsig0_ok FW _); get. Qed.
Lemma w_bsig1 : Sha512Prims.spec_of_bsig1 FW. Proof. refine (Sha512Prims.bsig1_ok FW _); get. Qed.
Lemma w_ssig0 : Sha512Prims.spec_of_ssig0 FW. Proof. refine (Sha512Prims.ssig0_ok FW _); get. Qed.
Lemma w_ssig1 : Sha512Prims.spec_of_ssig1 FW. Proof. refine (Sha512Prims.ssig1_ok FW _); get. Qed.
Lemma w_be32 : Sha512Block.spec_of_be32 FW. Proof. refine (Sha512Block.be32_ok FW _); get. Qed.
Lemma w_put_be32 : Sha512Tail.spec_of_put_be32 FW. Proof. refine (Sha512Tail.put_be32_ok FW _); get. Qed.
Lemma w_pad_step : Sha512Tail.spec_of_pad_step FW. Proof. refine (Sha512Tail.pad_step_ok FW _); get. Qed.
Lemma w_copy_step : Sha512Fold.spec_of_copy_step FW. Proof. refine (Sha512Fold.copy_step_ok FW _); get. Qed.
Lemma w_copy_out : Sha512Tail.spec_of_copy_out FW.
Proof. refine (Sha512Tail.copy_out_ok FW _ w_put_be32 w_put_be32); get. Qed.
Lemma w_blk_step : Sha512Steps.spec_of_blk_step FW. Proof. refine (Sha512Steps.blk_step_ok FW _ w_be32); get. Qed.
Lemma w_sched_step : Sha512Sched.spec_of_sched_step FW.
Proof. refine (Sha512Sched.sched_step_ok FW _ w_ssig1 w_ssig0 w_add64 w_add64 w_add64); get. Qed.
Lemma w_round_step : Sha512Round.spec_of_round_step FW.
Proof. refine (Sha512Round.round_step_ok FW _ w_bsig1 w_add64 w_add64 w_add64 w_add64 w_bsig0 w_add64 w_add64 w_add64); get. Qed.
Lemma w_fold_step : Sha512Fold.spec_of_fold_step FW. Proof. refine (Sha512Fold.fold_step_ok FW _ w_add64); get. Qed.
Lemma w_compress : Sha512Compress.spec_of_compress FW.
Proof. refine (Sha512Compress.compress_ok FW _ w_blk_step w_sched_step w_copy_step w_round_step w_fold_step); get. Qed.
Lemma w_sha512_len : Sha512Main.spec_of_sha512_len FW.
Proof. refine (Sha512Main.sha512_len_ok FW _ w_compress w_pad_step w_put_be32 w_put_be32 w_compress w_copy_out); get. Qed.
Lemma w_xpad_step : spec_of_xpad_step FW. Proof. refine (xpad_step_ok FW _); get. Qed.
Lemma w_hmac : spec_of_hmac_sha512 FW.
Proof. refine (hmac_ok FW _ w_xpad_step w_sha512_len w_xpad_step w_sha512_len); get. Qed.
Lemma w_put_len8 : spec_of_put_len8 FW. Proof. refine (put_len8_ok FW _ w_put_be32); get. Qed.
Lemma w_copy_byte : spec_of_copy_byte FW. Proof. refine (copy_byte_ok FW _); get. Qed.
Lemma w_copy_bytes : spec_of_copy_bytes FW. Proof. refine (copy_bytes_ok FW _ w_copy_byte); get. Qed.
Lemma w_report_msg : spec_of_report_msg FW.
Proof.
  refine (report_msg_ok FW _ w_copy_bytes w_put_len8 w_put_len8 w_copy_bytes w_copy_bytes w_put_len8
            w_copy_bytes); get.
Qed.
Lemma w_report : spec_of_attest_report FW.
Proof. refine (report_ok FW _ w_report_msg w_hmac); get. Qed.
Lemma w_wipe_byte : spec_of_wipe_byte FW. Proof. refine (wipe_byte_ok FW _); get. Qed.
Lemma w_wipe : spec_of_wipe FW. Proof. refine (wipe_ok FW _ w_wipe_byte); get. Qed.

(** Le contrat de [attest_report_wiped] sur la table [fs_wiped], sans hypothèse d'appelé. *)
Theorem attest_report_wiped_closed : spec_of_attest_report_wiped FW.
Proof. refine (attest_report_wiped_ok FW _ w_report w_wipe w_wipe w_wipe); get. Qed.
End Closed.

Local Instance pick0 : PickSp := fun _ => Zmod.zero.

(** ---- témoin : mémoire de [ReportClosed.run_layout], zones de travail remplies de 0xaa ---- *)
Module E := Attest.Instance.Exemple.

Theorem wiped_witness : exists m d buf ob out kp ws (pre old obuf work : list Init.Byte.byte) R0,
  (arr buf (pre ++ old) * arr ob obuf * arr ws work * R0)%sep m /\
  pre ++ old <> zeros (List.length (pre ++ old)) /\ obuf <> zeros 192 /\ work <> zeros 1024 /\
  LeakageWeakestPrecondition.call FW "attest_report_wiped" [] [] m [d; buf; ob; out; kp; ws]
    (fun _ t' m' _ => t' = [] /\ exists R',
       (arr buf (zeros (List.length (pre ++ old))) * arr ob (zeros 192) * arr ws (zeros 1024) *
        arr out (EN.HMAC E.key (EN.message E.dom E.nonce (EN.SHA512 E.image) E.out)) * R')%sep m').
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
  exists (memr E.key E.dom E.nonce hs E.out pre old obuf0 out0 work0 ks0), (at0 0), (at0 a_buf), (at0 a_ob),
    (at0 (a_ob + 192)), (at0 (a_ob + 192 + 64)), (at0 (a_ob + 192 + 64 + 640)).
  exists pre, old, obuf0, work0. eexists.
  split; [subst a_ob a_buf nk nd nn no; ecancel_assumption|].
  split; [discriminate|]. split; [discriminate|]. split; [discriminate|].
  assert (U : forall z, 0 <= z < 2 ^ 32 -> Zmod.unsigned (bits.of_Z 32 z) = z)
    by (intros; apply bits.unsigned_of_Z_small; assumption).
  eapply LeakageSemantics.weaken_call.
  - apply (attest_report_wiped_closed (at0 0) (at0 a_buf) (at0 a_ob) (at0 (a_ob + 192)) (at0 (a_ob + 192 + 64))
             (at0 (a_ob + 192 + 64 + 640)) (at0 36) (bits.of_Z 32 nk) (at0 (36 + nk)) (bits.of_Z 32 nd)
             (at0 (36 + nk + nd)) (bits.of_Z 32 nn) (at0 (36 + nk + nd + nn)) (at0 (36 + nk + nd + nn + 64))
             (bits.of_Z 32 no) E.key E.dom E.nonce hs E.out pre old obuf0 out0 work0 ks0 (emp True) [] []
             (memr E.key E.dom E.nonce hs E.out pre old obuf0 out0 work0 ks0)).
    unfold desc in L. subst a_ob a_buf nk nd nn no.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hk (conj Hh (conj Hpre (conj Hol (conj _ (conj Hob
      (conj Ho0 (conj Hw (conj Hks HK)))))))))))))).
    + ecancel_assumption.
    + apply U. lia.
    + apply U. lia.
    + apply U. lia.
    + apply U. lia.
    + rewrite Hol. lia.
  - cbv beta. intros k' t' m' rets (len & _ & HT & _ & HM & _).
    split; [exact HT|].
    assert (Lb : (128 + List.length (EN.message E.dom E.nonce hs E.out))%nat = List.length (pre ++ old))
      by (rewrite message_length, length_app, Hpre, Hol by exact Hh; reflexivity).
    rewrite Lb in HM. eexists. ecancel_assumption.
Qed.

Print Assumptions attest_report_wiped_closed.
Print Assumptions wiped_witness.
