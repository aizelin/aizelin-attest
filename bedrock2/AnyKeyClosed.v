(** [attest_any_key_ok] fermé sur la table concrète des fonctions, puis témoins : clés de 32, 128, 129 et 131 octets
    (la dernière est celle du cas 6 de la RFC 4231), zone [hk] non nulle au départ. *)
From Stdlib Require Import ZArith List String Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Word.LittleEndianList coqutil.Byte coqutil.Map.Interface.
Require Import bedrock2.Syntax bedrock2.Semantics bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars.
Require Import bedrock2.LeakageSemantics bedrock2.LeakageWeakestPrecondition bedrock2.FE310CSemantics.
Require Import coqutil.Map.OfListWord coqutil.Map.SortedListWord coqutil.Map.SortedListString coqutil.Macros.WithBaseName.
From AizelinSB Require Import Sha512Code Sha512Mem Sha512Sched Sha512Main DiceMain.
From AizelinSB Require Sha512 Sha512Prims Sha512Block Sha512Steps Sha512Round Sha512Fold Sha512Compress Sha512Tail.
From Attest Require Sha512 Hex Hmac Protocole Encodage Instance.
From AizelinHmac Require Import HmacCode HmacMain HmacClosed ReportCode ReportMain ReportClosed MeasureCode MeasureMain MeasureClosed WipeCode WipeMain FullCode FullMain FullClosed AnyKeyCode AnyKeyMain.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Local Existing Instance coqutil.Map.SortedListString.map.
Local Existing Instance coqutil.Map.SortedListString.ok.
Local Existing Instance mem32.
Local Existing Instance mem32_ok.
Local Notation arr := (array ptsto (bits.of_Z 32 1)).

Module P := Attest.Protocole.
Module I := Attest.Instance.
Module E := Attest.Instance.Exemple.

Definition fs_any : list (string * Syntax.func) := fs_full ++ &[,attest_any_key].
Definition FA := map.of_list fs_any.

Ltac geta := unfold FA; vm_compute; reflexivity.

Section Closed.
  Context {pick_sp: PickSp}.

Lemma f_add64 : Sha512Prims.spec_of_add64 FA. Proof. refine (Sha512Prims.add64_ok FA _); geta. Qed.
Lemma f_bsig0 : Sha512Prims.spec_of_bsig0 FA. Proof. refine (Sha512Prims.bsig0_ok FA _); geta. Qed.
Lemma f_bsig1 : Sha512Prims.spec_of_bsig1 FA. Proof. refine (Sha512Prims.bsig1_ok FA _); geta. Qed.
Lemma f_ssig0 : Sha512Prims.spec_of_ssig0 FA. Proof. refine (Sha512Prims.ssig0_ok FA _); geta. Qed.
Lemma f_ssig1 : Sha512Prims.spec_of_ssig1 FA. Proof. refine (Sha512Prims.ssig1_ok FA _); geta. Qed.
Lemma f_be32 : Sha512Block.spec_of_be32 FA. Proof. refine (Sha512Block.be32_ok FA _); geta. Qed.
Lemma f_put_be32 : Sha512Tail.spec_of_put_be32 FA. Proof. refine (Sha512Tail.put_be32_ok FA _); geta. Qed.
Lemma f_pad_step : Sha512Tail.spec_of_pad_step FA. Proof. refine (Sha512Tail.pad_step_ok FA _); geta. Qed.
Lemma f_copy_step : Sha512Fold.spec_of_copy_step FA. Proof. refine (Sha512Fold.copy_step_ok FA _); geta. Qed.
Lemma f_copy_out : Sha512Tail.spec_of_copy_out FA.
Proof. refine (Sha512Tail.copy_out_ok FA _ f_put_be32 f_put_be32); geta. Qed.
Lemma f_blk_step : Sha512Steps.spec_of_blk_step FA. Proof. refine (Sha512Steps.blk_step_ok FA _ f_be32); geta. Qed.
Lemma f_sched_step : Sha512Sched.spec_of_sched_step FA.
Proof. refine (Sha512Sched.sched_step_ok FA _ f_ssig1 f_ssig0 f_add64 f_add64 f_add64); geta. Qed.
Lemma f_round_step : Sha512Round.spec_of_round_step FA.
Proof. refine (Sha512Round.round_step_ok FA _ f_bsig1 f_add64 f_add64 f_add64 f_add64 f_bsig0 f_add64 f_add64 f_add64); geta. Qed.
Lemma f_fold_step : Sha512Fold.spec_of_fold_step FA. Proof. refine (Sha512Fold.fold_step_ok FA _ f_add64); geta. Qed.
Lemma f_compress : Sha512Compress.spec_of_compress FA.
Proof. refine (Sha512Compress.compress_ok FA _ f_blk_step f_sched_step f_copy_step f_round_step f_fold_step); geta. Qed.
Lemma f_sha512_len : Sha512Main.spec_of_sha512_len FA.
Proof. refine (Sha512Main.sha512_len_ok FA _ f_compress f_pad_step f_put_be32 f_put_be32 f_compress f_copy_out); geta. Qed.
Lemma f_xpad_step : spec_of_xpad_step FA. Proof. refine (xpad_step_ok FA _); geta. Qed.
Lemma f_hmac : spec_of_hmac_sha512 FA.
Proof. refine (hmac_ok FA _ f_xpad_step f_sha512_len f_xpad_step f_sha512_len); geta. Qed.
Lemma f_put_len8 : spec_of_put_len8 FA. Proof. refine (put_len8_ok FA _ f_put_be32); geta. Qed.
Lemma f_copy_byte : spec_of_copy_byte FA. Proof. refine (copy_byte_ok FA _); geta. Qed.
Lemma f_copy_bytes : spec_of_copy_bytes FA. Proof. refine (copy_bytes_ok FA _ f_copy_byte); geta. Qed.
Lemma f_report_msg : spec_of_report_msg FA.
Proof.
  refine (report_msg_ok FA _ f_copy_bytes f_put_len8 f_put_len8 f_copy_bytes f_copy_bytes f_put_len8
            f_copy_bytes); geta.
Qed.

Lemma f_report : spec_of_attest_report FA. Proof. refine (report_ok FA _ f_report_msg f_hmac); geta. Qed.
Lemma f_measured : spec_of_attest_measured FA. Proof. refine (measured_ok FA _ f_sha512_len f_report); geta. Qed.
Lemma f_wipe_byte : spec_of_wipe_byte FA. Proof. refine (wipe_byte_ok FA _); geta. Qed.
Lemma f_wipe : spec_of_wipe FA. Proof. refine (wipe_ok FA _ f_wipe_byte); geta. Qed.

Lemma f_measured_wiped : spec_of_attest_measured_wiped FA.
Proof. refine (attest_measured_wiped_ok FA _ f_measured f_wipe f_wipe f_wipe); geta. Qed.

(** Le contrat d'[attest_any_key] sur la table [fs_any], sans hypothèse d'appelé. *)
Theorem attest_any_key_closed : spec_of_attest_any_key FA.
Proof. refine (attest_any_key_ok FA _ f_sha512_len f_measured_wiped f_wipe); geta. Qed.
End Closed.

Local Existing Instance pick0.

Definition key128 : list Init.Byte.byte := repeat Byte.xaa 128.
Definition key129 : list Init.Byte.byte := repeat Byte.xaa 129.
(** La clé du cas 6 de la RFC 4231 : 131 octets 0xaa. *)
Definition key131 : list Init.Byte.byte := repeat Byte.xaa 131.

(** Des octets ajoutés à la suite d'une mémoire forment une zone disjointe. *)
Lemma mem_ext (c x : list Init.Byte.byte) (P : mem32 -> Prop) : Z.of_nat (List.length (c ++ x)) <= 2 ^ 32 ->
  P (map.of_list_word_at (at0 0) c) ->
  sep P (arr (at0 (Z.of_nat (List.length c))) x) (map.of_list_word_at (at0 0) (c ++ x) : mem32).
Proof.
  intros Hl HP. pose proof (arr_mem (at0 0) (c ++ x) Hl) as H.
  apply array_append in H.
  destruct H as (m1 & m2 & Hs & H1 & H2).
  assert (Hc : Z.of_nat (List.length c) <= 2 ^ 32) by (rewrite length_app in Hl; lia).
  apply (proj1 (array1_iff_eq_of_list_word_at (at0 0) c Hc m1)) in H1. cbv beta in H1. rewrite <- H1 in Hs.
  exists (map.of_list_word_at (at0 0) c), m2. split; [exact Hs|]. split; [exact HP|].
  replace (at0 (Z.of_nat (List.length c)))
    with (Zmod.add (at0 0) (bits.of_Z 32 (Zmod.unsigned (bits.of_Z 32 1) * Z.of_nat (List.length c)))); [exact H2|].
  unfold at0. rewrite (bits.unsigned_of_Z_small 1) by lia. rewrite Z.mul_1_l.
  change (bits.of_Z 32 0) with (@Zmod.zero (2 ^ 32)). apply Zmod.add_0_l.
Qed.

(** Appel concret sur une clé quelconque de moins de 1 Kio. La zone [hk] suit les autres en mémoire. *)
Lemma any_exemple (key img : list Init.Byte.byte) :
  Z.of_nat (List.length key) < 2 ^ 10 -> Z.of_nat (List.length img) < 2 ^ 20 ->
  exists m d buf ob out kp ws akey aimg ah hk (pre old obuf work : list Init.Byte.byte),
  (exists R, (arr akey key * arr aimg img * arr ah (repeat Byte.xaa 64) * arr buf (pre ++ old) * arr ob obuf *
              arr ws work * arr hk (repeat Byte.xaa 64) * R)%sep m) /\
  pre ++ old <> zeros (List.length (pre ++ old)) /\ obuf <> zeros 192 /\ work <> zeros 1024 /\
  LeakageWeakestPrecondition.call FA "attest_any_key" [] [] m [d; buf; ob; out; kp; ws; hk]
    (fun _ t' m' _ => t' = [] /\ exists R',
       (arr akey key * arr aimg img * arr ah (EN.SHA512 img) *
        arr buf (zeros (List.length (pre ++ old))) * arr ob (zeros 192) * arr ws (zeros 1024) * arr hk (zeros 64) *
        arr out (EN.HMAC key (EN.message E.dom E.nonce (EN.SHA512 img) E.out)) * R')%sep m').
Proof.
  intros Hkb Hi.
  set (hk0 := repeat Byte.xaa 64).
  assert (Hhk : List.length hk0 = 64%nat) by apply repeat_length.
  set (h0 := repeat Byte.xaa 64).
  set (pre := repeat Byte.xaa 128).
  set (old := repeat Byte.xaa (96 + List.length E.dom + List.length E.nonce + List.length E.out)).
  assert (Hh : List.length h0 = 64%nat) by apply repeat_length.
  assert (Hpre : List.length pre = 128%nat) by apply repeat_length.
  assert (Hol : List.length old = (96 + List.length E.dom + List.length E.nonce + List.length E.out)%nat)
    by apply repeat_length.
  assert (Big : Z.of_nat (List.length key) + Z.of_nat (List.length E.dom) + Z.of_nat (List.length E.nonce) +
    Z.of_nat (List.length E.out) + Z.of_nat (List.length img) < 2 ^ 30).
  { replace (List.length E.dom) with 17%nat by (vm_compute; reflexivity).
    replace (List.length E.nonce) with 16%nat by (vm_compute; reflexivity).
    replace (List.length E.out) with 2%nat by (vm_compute; reflexivity). lia. }
  assert (Hks : List.length ks0 = 80%nat) by (vm_compute; reflexivity).
  assert (HK : vals ks0 = AizelinSB.Sha512.K) by (vm_compute; reflexivity).
  assert (Hob : List.length obuf0 = 192%nat) by reflexivity.
  assert (Ho0 : List.length out0 = 64%nat) by reflexivity.
  assert (Hw : List.length work0 = 1024%nat) by reflexivity.
  pose proof (run_layout key E.dom E.nonce h0 E.out img pre old obuf0 out0 work0 ks0 Hh Big Hpre Hol Hob Ho0 Hw Hks)
    as L.
  set (nk := Z.of_nat (List.length key)) in *. set (nd := Z.of_nat (List.length E.dom)) in *.
  set (nn := Z.of_nat (List.length E.nonce)) in *. set (no := Z.of_nat (List.length E.out)) in *.
  set (ni := Z.of_nat (List.length img)) in *.
  set (a_img := 44 + nk + nd + nn + 64 + no).
  set (a_buf := a_img + ni).
  set (a_ob := a_buf + (128 + (96 + nd + nn + no))).
  assert (U : forall z, 0 <= z < 2 ^ 32 -> Zmod.unsigned (bits.of_Z 32 z) = z)
    by (intros; apply bits.unsigned_of_Z_small; assumption).
  set (cont := content key E.dom E.nonce h0 E.out img pre old obuf0 out0 work0 ks0).
  assert (Lc : Z.of_nat (List.length (cont ++ hk0)) <= 2 ^ 32).
  { assert (Lk : List.length (of_pairs ks0) = 640%nat) by (vm_compute; reflexivity).
    assert (Ld : List.length E.dom = 17%nat) by (vm_compute; reflexivity).
    assert (Ln : List.length E.nonce = 16%nat) by (vm_compute; reflexivity).
    assert (Lo : List.length E.out = 2%nat) by (vm_compute; reflexivity).
    subst cont. unfold content.
    repeat match goal with |- context [List.length (?x ++ ?y)] => rewrite (length_app x y) end.
    rewrite !wb_len, Hhk, Hpre, Hol, Hob, Ho0, Hw, Hh, Lk, Ld, Ln, Lo. subst nk ni. lia. }
  pose proof (mem_ext cont hk0 _ Lc L) as L'. clear L.
  set (ahk := at0 (Z.of_nat (List.length cont))) in *.
  exists (map.of_list_word_at (at0 0) (cont ++ hk0) : mem32), (at0 0), (at0 a_buf), (at0 a_ob),
    (at0 (a_ob + 192)), (at0 (a_ob + 192 + 64)), (at0 (a_ob + 192 + 64 + 640)), (at0 44), (at0 a_img),
    (at0 (44 + nk + nd + nn)), ahk.
  exists pre, old, obuf0, work0.
  unfold desc in L'.
  split; [eexists; subst a_ob a_buf a_img nk nd nn no; ecancel_assumption|].
  split; [discriminate|]. split; [discriminate|]. split; [discriminate|].
  eapply LeakageSemantics.weaken_call.
  - apply (attest_any_key_closed (at0 0) (at0 a_buf) (at0 a_ob) (at0 (a_ob + 192)) (at0 (a_ob + 192 + 64))
             (at0 (a_ob + 192 + 64 + 640)) ahk (at0 44) (bits.of_Z 32 nk) (at0 (44 + nk)) (bits.of_Z 32 nd)
             (at0 (44 + nk + nd)) (bits.of_Z 32 nn) (at0 (44 + nk + nd + nn)) (at0 (44 + nk + nd + nn + 64))
             (bits.of_Z 32 no) (at0 a_img) (bits.of_Z 32 ni)
             key E.dom E.nonce h0 E.out img pre old obuf0 out0 work0 hk0 ks0 (emp True) [] []
             (map.of_list_word_at (at0 0) (cont ++ hk0) : mem32)).
    subst a_ob a_buf a_img nk nd nn no.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hh (conj Hpre (conj Hol (conj _ (conj Hob
      (conj Ho0 (conj Hw (conj Hks (conj HK Hhk))))))))))))))).
    + ecancel_assumption.
    + apply U. lia.
    + apply U. lia.
    + apply U. lia.
    + apply U. lia.
    + apply U. lia.
    + rewrite Hol. lia.
  - cbv beta. intros k' t' m' rets (len & _ & HT & _ & HM & _).
    split; [exact HT|].
    assert (Lb : (128 + List.length (EN.message E.dom E.nonce (EN.SHA512 img) E.out))%nat = List.length (pre ++ old))
      by (rewrite message_length, length_app, Hpre, Hol by apply EN.SHA512_length; reflexivity).
    rewrite Lb in HM. eexists. ecancel_assumption.
Qed.

(** Seuils et cas fautifs sur le modèle : le tag d'une clé de 129 ou 131 octets n'est pas celui de la clé tronquée à
    128 octets ; la clé de 131 octets et son SHA-512 donnent le même tag. *)
Definition msg_w : list Init.Byte.byte := EN.message E.dom E.nonce (EN.SHA512 E.image) E.out.
Lemma key129_differe : EN.HMAC key129 msg_w <> EN.HMAC key128 msg_w.
Proof. vm_compute. discriminate. Qed.

Lemma key131_differe : EN.HMAC key131 msg_w <> EN.HMAC (firstn 128 key131) msg_w.
Proof. vm_compute. discriminate. Qed.

Lemma key131_empreinte : EN.HMAC key131 msg_w = EN.HMAC (EN.SHA512 key131) msg_w.
Proof. apply HMAC_long_key. vm_compute. lia. Qed.

(** Témoin : pour les clés de 32, 128, 129 et 131 octets, l'appel est possible sur une mémoire aux zones de travail non
    nulles et écrit le HMAC de cette clé. *)
Theorem any_key_witness :
  Forall (fun key : list Init.Byte.byte =>
    exists m d buf ob out kp ws akey aimg ah hk (pre old obuf work : list Init.Byte.byte),
      (exists R, (arr akey key * arr aimg E.image * arr ah (repeat Byte.xaa 64) * arr buf (pre ++ old) * arr ob obuf *
                  arr ws work * arr hk (repeat Byte.xaa 64) * R)%sep m) /\
      pre ++ old <> zeros (List.length (pre ++ old)) /\ obuf <> zeros 192 /\ work <> zeros 1024 /\
      LeakageWeakestPrecondition.call FA "attest_any_key" [] [] m [d; buf; ob; out; kp; ws; hk]
        (fun _ t' m' _ => t' = [] /\ exists R',
           (arr akey key * arr aimg E.image * arr ah (EN.SHA512 E.image) *
            arr buf (zeros (List.length (pre ++ old))) * arr ob (zeros 192) * arr ws (zeros 1024) * arr hk (zeros 64) *
            arr out (EN.HMAC key msg_w) * R')%sep m'))
    [E.key; key128; key129; key131].
Proof.
  repeat apply Forall_cons; try apply Forall_nil; apply any_exemple; vm_compute; reflexivity.
Qed.

Print Assumptions attest_any_key_closed.
Print Assumptions any_key_witness.
