(** [hmac_ok] fermé sur la table concrète des fonctions (aucune hypothèse d'appelé), puis témoin de non-vacuité : sur une
    mémoire concrète (RFC 4231, cas 1), [hmac_sha512] termine et écrit le tag de la RFC ; et cas fautif : ce tag n'est pas
    celui qu'on obtient en inversant les deux bourrages. *)
From Stdlib Require Import ZArith List String Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Map.Interface.
Require Import bedrock2.Syntax bedrock2.Semantics bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars.
Require Import bedrock2.LeakageSemantics bedrock2.LeakageWeakestPrecondition bedrock2.FE310CSemantics.
Require Import coqutil.Map.OfListWord coqutil.Map.SortedListWord coqutil.Map.SortedListString coqutil.Macros.WithBaseName.
From AizelinSB Require Import Sha512Code Sha512Mem Sha512Sched Sha512Main DiceMain.
From AizelinSB Require Sha512 Sha512Prims Sha512Block Sha512Steps Sha512Round Sha512Fold Sha512Compress Sha512Tail.
From Attest Require Sha512 Hex Hmac TestHmac.
From AizelinHmac Require Import HmacCode HmacMain.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Local Existing Instance coqutil.Map.SortedListString.map.
Local Existing Instance coqutil.Map.SortedListString.ok.
Local Instance mem32 : map.map (bits 32) Init.Byte.byte := SortedListWord.map 32 byte.
Local Instance mem32_ok : map.ok mem32 := SortedListWord.ok 32 byte.
Local Instance pick0 : PickSp := fun _ => Zmod.zero.
Local Notation arr := (array ptsto (bits.of_Z 32 1)).

Definition fs_hmac : list (string * Syntax.func) :=
  &[,add64; bsig0; bsig1; ssig0; ssig1; be32; put_be32; blk_step; sched_step; round_step; copy_step; fold_step; compress;
     pad_step; copy_out; sha512; xpad_step; hmac_sha512].
Definition FH := map.of_list fs_hmac.

Ltac get := unfold FH; vm_compute; reflexivity.

Lemma s_add64 : Sha512Prims.spec_of_add64 FH. Proof. refine (Sha512Prims.add64_ok FH _); get. Qed.
Lemma s_bsig0 : Sha512Prims.spec_of_bsig0 FH. Proof. refine (Sha512Prims.bsig0_ok FH _); get. Qed.
Lemma s_bsig1 : Sha512Prims.spec_of_bsig1 FH. Proof. refine (Sha512Prims.bsig1_ok FH _); get. Qed.
Lemma s_ssig0 : Sha512Prims.spec_of_ssig0 FH. Proof. refine (Sha512Prims.ssig0_ok FH _); get. Qed.
Lemma s_ssig1 : Sha512Prims.spec_of_ssig1 FH. Proof. refine (Sha512Prims.ssig1_ok FH _); get. Qed.
Lemma s_be32 : Sha512Block.spec_of_be32 FH. Proof. refine (Sha512Block.be32_ok FH _); get. Qed.
Lemma s_put_be32 : Sha512Tail.spec_of_put_be32 FH. Proof. refine (Sha512Tail.put_be32_ok FH _); get. Qed.
Lemma s_pad_step : Sha512Tail.spec_of_pad_step FH. Proof. refine (Sha512Tail.pad_step_ok FH _); get. Qed.
Lemma s_copy_step : Sha512Fold.spec_of_copy_step FH. Proof. refine (Sha512Fold.copy_step_ok FH _); get. Qed.
Lemma s_copy_out : Sha512Tail.spec_of_copy_out FH.
Proof. refine (Sha512Tail.copy_out_ok FH _ s_put_be32 s_put_be32); get. Qed.
Lemma s_blk_step : Sha512Steps.spec_of_blk_step FH. Proof. refine (Sha512Steps.blk_step_ok FH _ s_be32); get. Qed.
Lemma s_sched_step : Sha512Sched.spec_of_sched_step FH.
Proof. refine (Sha512Sched.sched_step_ok FH _ s_ssig1 s_ssig0 s_add64 s_add64 s_add64); get. Qed.
Lemma s_round_step : Sha512Round.spec_of_round_step FH.
Proof. refine (Sha512Round.round_step_ok FH _ s_bsig1 s_add64 s_add64 s_add64 s_add64 s_bsig0 s_add64 s_add64 s_add64); get. Qed.
Lemma s_fold_step : Sha512Fold.spec_of_fold_step FH. Proof. refine (Sha512Fold.fold_step_ok FH _ s_add64); get. Qed.
Lemma s_compress : Sha512Compress.spec_of_compress FH.
Proof. refine (Sha512Compress.compress_ok FH _ s_blk_step s_sched_step s_copy_step s_round_step s_fold_step); get. Qed.
Lemma s_sha512_len : Sha512Main.spec_of_sha512_len FH.
Proof. refine (Sha512Main.sha512_len_ok FH _ s_compress s_pad_step s_put_be32 s_put_be32 s_compress s_copy_out); get. Qed.
Lemma s_xpad_step : spec_of_xpad_step FH. Proof. refine (xpad_step_ok FH _); get. Qed.

(** Le contrat de [hmac_sha512] sur la table [fs_hmac], sans hypothèse d'appelé. *)
Theorem hmac_closed : spec_of_hmac_sha512 FH.
Proof. refine (hmac_ok FH _ s_xpad_step s_sha512_len s_xpad_step s_sha512_len); get. Qed.

(** ---- témoin ---- *)
Definition key0 : list Init.Byte.byte := repeat Byte.x0b 20.
Definition msg0 : list Init.Byte.byte := List.map byte.of_Z [0x48; 0x69; 0x20; 0x54; 0x68; 0x65; 0x72; 0x65]. (* "Hi There" *)
Definition pre0 : list Init.Byte.byte := repeat Byte.xaa 128.
Definition obuf0 : list Init.Byte.byte := repeat Byte.xaa 192.
Definition out0 : list Init.Byte.byte := repeat Byte.x55 64.
Definition work0 : list Init.Byte.byte := repeat Byte.xaa 1024.
Definition ks0 : list (bits 32 * bits 32) :=
  List.map (fun z => (bits.of_Z 32 (z / 4294967296), bits.of_Z 32 (z mod 4294967296))) AizelinSB.Sha512.K.
Definition content : list Init.Byte.byte :=
  key0 ++ ((pre0 ++ msg0) ++ (obuf0 ++ (out0 ++ (of_pairs ks0 ++ work0)))).
Definition at_ (c : Z) : bits 32 := bits.of_Z 32 (4096 + c).
Definition mem0 : mem32 := map.of_list_word_at (at_ 0) content.

(** Tag du cas 1 de la RFC 4231. *)
Definition tag1 : string :=
  "87aa7cdea5ef619d4ff0b4241a1d6cb02379f4e2ce4ec2787ad0b30545e17cdedaa833b7d6b8a702038b274eaea3f4e4be9d914eeb61f1702e696c203a126854".

(** Spécification fautive : les deux bourrages inversés. *)
Definition hmac_inverse (k m : list Z) : list Z :=
  let kb := Hmac.key_block k in
  Attest.Sha512.sha512 (Hmac.xor_pad 0x36 kb ++ Attest.Sha512.sha512 (Hmac.xor_pad 0x5c kb ++ m)).

Lemma tag1_spec : Hex.bytes_to_hex (Hmac.hmac_sha512 (mz key0) (mz msg0)) = tag1.
Proof. vm_compute. reflexivity. Qed.

Lemma tag1_inverse : Hex.bytes_to_hex (hmac_inverse (mz key0) (mz msg0)) <> tag1.
Proof. vm_compute. discriminate. Qed.

Lemma cut2 (a a' : bits 32) (l1 l2 : list Init.Byte.byte) :
  a' = Zmod.add a (bits.of_Z 32 (Z.of_nat (List.length l1))) -> Lift1Prop.iff1 (arr a (l1 ++ l2)) (sep (arr a l1) (arr a' l2)).
Proof.
  intros ->. etransitivity; [apply array_append|].
  rewrite unit_size, Z.mul_1_l. reflexivity.
Qed.

Lemma arr_of_list (a : bits 32) (bs : list Init.Byte.byte) : Z.of_nat (List.length bs) <= 2 ^ 32 ->
  arr a bs (map.of_list_word_at a bs : mem32).
Proof. intros H. apply (proj2 (array1_iff_eq_of_list_word_at a bs H (map.of_list_word_at a bs))). reflexivity. Qed.

Ltac addr := apply Zmod.unsigned_inj; vm_compute; reflexivity.

Lemma layout :
  (arr (at_ 0) key0 * (arr (at_ 20) (pre0 ++ msg0) * (arr (at_ 156) obuf0 * (arr (at_ 348) out0 *
   (parr (at_ 412) ks0 * (arr (at_ 1052) work0 * emp True))))))%sep mem0.
Proof.
  assert (Hl : Z.of_nat (List.length content) <= 2 ^ 32) by (vm_compute; discriminate).
  pose proof (arr_of_list (at_ 0) content Hl) as H. unfold mem0.
  remember (map.of_list_word_at (at_ 0) content : mem32) as mm eqn:Emm. clear Emm.
  unfold content in H.
  seprewrite_in (cut2 (at_ 0) (at_ 20) key0 ((pre0 ++ msg0) ++ (obuf0 ++ (out0 ++ (of_pairs ks0 ++ work0)))) ltac:(addr)) H.
  seprewrite_in (cut2 (at_ 20) (at_ 156) (pre0 ++ msg0) (obuf0 ++ (out0 ++ (of_pairs ks0 ++ work0))) ltac:(addr)) H.
  seprewrite_in (cut2 (at_ 156) (at_ 348) obuf0 (out0 ++ (of_pairs ks0 ++ work0)) ltac:(addr)) H.
  seprewrite_in (cut2 (at_ 348) (at_ 412) out0 (of_pairs ks0 ++ work0) ltac:(addr)) H.
  seprewrite_in (cut2 (at_ 412) (at_ 1052) (of_pairs ks0) work0 ltac:(addr)) H.
  seprewrite_in (bytes_parr ks0 (at_ 412)) H.
  ecancel_assumption.
Qed.

Theorem hmac_witness :
  LeakageWeakestPrecondition.call FH "hmac_sha512" [] [] mem0
    [at_ 0; bits.of_Z 32 20; at_ 20; bits.of_Z 32 8; at_ 156; at_ 348; at_ 412; at_ 1052]
    (fun _ tr' m' rets => rets = [] /\ tr' = [] /\ exists pre' obuf' o' work',
       (arr (at_ 0) key0 * arr (at_ 20) (pre' ++ msg0) * arr (at_ 156) obuf' * arr (at_ 348) o' * parr (at_ 412) ks0 *
        arr (at_ 1052) work' * emp True)%sep m' /\
       Hex.bytes_to_hex (mz o') = tag1 /\ mz o' <> hmac_inverse (mz key0) (mz msg0)).
Proof.
  eapply LeakageSemantics.weaken_call.
  - apply (hmac_closed (at_ 0) (bits.of_Z 32 20) (at_ 20) (bits.of_Z 32 8) (at_ 156) (at_ 348) (at_ 412) (at_ 1052)
             key0 pre0 msg0 obuf0 out0 work0 ks0 (emp True) [] [] mem0).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))).
    + pose proof layout as H. ecancel_assumption.
    + vm_compute. reflexivity.
    + vm_compute. lia.
    + reflexivity.
    + vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + vm_compute. reflexivity.
  - cbv beta. intros k' tr' m' rets (Hr & HT & _ & pre' & obuf' & o' & work' & Hm & _ & _ & _ & _ & Hv).
    split; [exact Hr|]. split; [exact HT|]. exists pre', obuf', o', work'. split; [exact Hm|].
    assert (E : Hex.bytes_to_hex (mz o') = tag1) by (rewrite Hv; exact tag1_spec).
    split; [exact E|]. intros C. apply tag1_inverse. rewrite <-C. exact E.
Qed.

Print Assumptions hmac_closed.
Print Assumptions hmac_witness.
