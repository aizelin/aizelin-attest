(** HMAC-SHA-512 (RFC 2104, FIPS 198-1), au-dessus de la spécification SHA-512 de [spec/Sha512.v].
    Exécutable par [vm_compute] ; octets = [Z] dans [0, 256).  Vecteurs de la RFC 4231 : [TestHmac.v]. *)
From Stdlib Require Import ZArith List Lia.
From Attest Require Sha512.
Import ListNotations.
Local Open Scope Z_scope.

(** Taille du bloc de SHA-512, en octets. *)
Definition block : nat := 128.

(** Clé ramenée à un bloc : hachée si elle est plus longue, puis complétée par des zéros. *)
Definition key_block (k : list Z) : list Z :=
  let k0 := if Nat.ltb block (length k) then Sha512.sha512 k else k in
  k0 ++ repeat 0 (block - length k0).

Definition xor_pad (c : Z) (k : list Z) : list Z := map (Z.lxor c) k.

Definition hmac_sha512 (k m : list Z) : list Z :=
  let kb := key_block k in
  Sha512.sha512 (xor_pad 0x5c kb ++ Sha512.sha512 (xor_pad 0x36 kb ++ m)).

(** * Largeur et bornes *)
Definition octet (z : Z) : Prop := 0 <= z < 256.

Lemma be_bytes_length n z : length (Sha512.be_bytes z n) = n.
Proof. revert z. induction n as [|n IH]; intros z; cbn; [reflexivity|]. rewrite length_app, IH. cbn. lia. Qed.

Lemma be_bytes_octets n z : Forall octet (Sha512.be_bytes z n).
Proof.
  revert z. induction n as [|n IH]; intros z; cbn [Sha512.be_bytes]; [constructor|].
  apply Forall_app. split; [apply IH|]. constructor; [|constructor]. apply Z.mod_pos_bound. lia.
Qed.

Lemma be_bytes_inj n : forall a b, 0 <= a < 256 ^ Z.of_nat n -> 0 <= b < 256 ^ Z.of_nat n ->
  Sha512.be_bytes a n = Sha512.be_bytes b n -> a = b.
Proof.
  induction n as [|n IH]; intros a b Ha Hb He.
  - cbn in Ha, Hb. lia.
  - cbn [Sha512.be_bytes] in He. apply app_inj_tail in He. destruct He as [He Hm].
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in Ha, Hb by lia.
    apply IH in He;
      [ rewrite (Z.div_mod a 256), (Z.div_mod b 256), He, Hm by lia; reflexivity
      | split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]
      | split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia] ].
Qed.

Lemma compress_length h b : length h = 8%nat -> length (Sha512.compress h b) = 8%nat.
Proof.
  intros Hh. unfold Sha512.compress. rewrite length_map, length_combine, Hh.
  destruct (Sha512.rounds _ _ _) as [[[[[[[? ?] ?] ?] ?] ?] ?] ?]. reflexivity.
Qed.

Lemma blocks_fold_length fuel : forall h bs, length h = 8%nat -> length (Sha512.blocks_fold h bs fuel) = 8%nat.
Proof.
  induction fuel as [|f IH]; intros h bs Hh; cbn [Sha512.blocks_fold]; [exact Hh|].
  destruct bs; [exact Hh|]. apply IH, compress_length, Hh.
Qed.

Lemma flat_be_length l : length (flat_map (fun w => Sha512.be_bytes w 8) l) = (8 * length l)%nat.
Proof.
  induction l as [|w l IH]; [reflexivity|]. cbn [flat_map length].
  rewrite length_app, IH, be_bytes_length. lia.
Qed.

Lemma sha512_length m : length (Sha512.sha512 m) = 64%nat.
Proof.
  unfold Sha512.sha512. rewrite flat_be_length, blocks_fold_length; [reflexivity|]. vm_compute. reflexivity.
Qed.

Lemma sha512_octets m : Forall octet (Sha512.sha512 m).
Proof.
  unfold Sha512.sha512. generalize (Sha512.blocks_fold Sha512.H0 (Sha512.pad m) (length (Sha512.pad m))).
  intros l. induction l as [|w l IH]; cbn [flat_map]; [constructor|].
  apply Forall_app. split; [apply be_bytes_octets | exact IH].
Qed.

Lemma hmac_length k m : length (hmac_sha512 k m) = 64%nat.
Proof. apply sha512_length. Qed.

Lemma hmac_octets k m : Forall octet (hmac_sha512 k m).
Proof. apply sha512_octets. Qed.
