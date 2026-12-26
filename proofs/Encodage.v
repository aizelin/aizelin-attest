(** Octets bornés, SHA-512 et HMAC-SHA-512 sur ces octets, et encodage du message d'attestation :

      long8(dom) ‖ dom ‖ long8(nonce) ‖ long8(empreinte) ‖ nonce ‖ empreinte ‖ long8(sortie) ‖ sortie

    [long8] est la longueur sur 8 octets, grand-boutiste.  L'encodage est injectif et sépare les domaines. *)
From Stdlib Require Import ZArith NArith List Lia.
From Stdlib Require Strings.Byte.
From Attest Require Sha512.
From Attest Require Import Hmac Protocole.
Import ListNotations.
Local Open Scope Z_scope.

(** * Octets *)
Definition zb (b : byte) : Z := Z.of_N (Byte.to_N b).
Definition bz (z : Z) : byte := match Byte.of_N (Z.to_N z) with Some b => b | None => Byte.x00 end.

Lemma zb_octet b : octet (zb b).
Proof. unfold octet, zb. pose proof (Byte.to_N_bounded b). lia. Qed.

Lemma bz_zb b : bz (zb b) = b.
Proof. unfold bz, zb. rewrite N2Z.id, Byte.of_to_N. reflexivity. Qed.

Lemma zb_bz z : octet z -> zb (bz z) = z.
Proof.
  unfold octet, bz, zb. intros Hz. destruct (Byte.of_N (Z.to_N z)) as [b|] eqn:Hb.
  - apply Byte.to_of_N in Hb. rewrite Hb. lia.
  - apply Byte.of_N_None_iff in Hb. lia.
Qed.

Lemma map_zb_bz l : Forall octet l -> map zb (map bz l) = l.
Proof. induction 1 as [|z l Hz _ IH]; cbn; [reflexivity|]. rewrite zb_bz, IH by exact Hz. reflexivity. Qed.

Lemma map_bz_inj l l' : Forall octet l -> Forall octet l' -> map bz l = map bz l' -> l = l'.
Proof. intros H H' He. rewrite <- (map_zb_bz l H), <- (map_zb_bz l' H'), He. reflexivity. Qed.

Definition SHA512 (m : bytes) : bytes := map bz (Sha512.sha512 (map zb m)).
Definition HMAC (k m : bytes) : bytes := map bz (hmac_sha512 (map zb k) (map zb m)).

(** Les conversions ne perdent rien : ce sont bien les fonctions des spécifications. *)
Lemma SHA512_spec m : map zb (SHA512 m) = Sha512.sha512 (map zb m).
Proof. apply map_zb_bz, sha512_octets. Qed.
Lemma HMAC_spec k m : map zb (HMAC k m) = hmac_sha512 (map zb k) (map zb m).
Proof. apply map_zb_bz, hmac_octets. Qed.

Lemma SHA512_length m : length (SHA512 m) = 64%nat.
Proof. unfold SHA512. rewrite length_map. apply sha512_length. Qed.
Lemma HMAC_length k m : length (HMAC k m) = 64%nat.
Proof. unfold HMAC. rewrite length_map. apply hmac_length. Qed.

(** * Longueurs *)
Definition len8 (k : nat) : bytes := map bz (Sha512.be_bytes (Z.of_nat k) 8).

(** Longueur représentable sur 8 octets. *)
Definition short (x : bytes) : Prop := Z.of_nat (length x) < 256 ^ 8.

Lemma len8_length k : length (len8 k) = 8%nat.
Proof. unfold len8. rewrite length_map. apply be_bytes_length. Qed.

Lemma len8_inj x y : short x -> short y -> len8 (length x) = len8 (length y) -> length x = length y.
Proof.
  unfold short, len8. intros Hx Hy He. apply map_bz_inj in He; try apply be_bytes_octets.
  apply be_bytes_inj in He; [lia | |]; change (Z.of_nat 8) with 8; lia.
Qed.

(** * Encodage du message *)
Definition header (dom : bytes) (nl hl : nat) : bytes := len8 (length dom) ++ dom ++ len8 nl ++ len8 hl.
Definition message (dom n h o : bytes) : bytes :=
  header dom (length n) (length h) ++ n ++ h ++ len8 (length o) ++ o.

Lemma len8_app_inj j k x y : len8 j ++ x = len8 k ++ y -> len8 j = len8 k /\ x = y.
Proof. apply app_same_len. rewrite !len8_length. reflexivity. Qed.

(** Un message préfixé par la longueur de son domaine détermine le domaine et la suite. *)
Lemma domain_prefix_inj d d' x x' : short d -> short d' ->
  len8 (length d) ++ d ++ x = len8 (length d') ++ d' ++ x' -> d = d' /\ x = x'.
Proof.
  intros Hd Hd' He. apply len8_app_inj in He. destruct He as [Hl He].
  apply app_same_len in He; [exact He|]. apply len8_inj; assumption.
Qed.

(** Aucune largeur n'est fixée ici ; la sortie n'a pas besoin d'être bornée. *)
Theorem message_inj dom n h o dom' n' h' o' :
  short dom -> short n -> short h -> short dom' -> short n' -> short h' ->
  message dom n h o = message dom' n' h' o' -> dom = dom' /\ n = n' /\ h = h' /\ o = o'.
Proof.
  intros Hd Hn Hh Hd' Hn' Hh' He. unfold message, header in He. rewrite <- !app_assoc in He.
  apply domain_prefix_inj in He; [|assumption..]. destruct He as [-> He].
  apply len8_app_inj in He. destruct He as [Hln He]. apply len8_app_inj in He. destruct He as [Hlh He].
  apply app_same_len in He; [|apply len8_inj; assumption]. destruct He as [-> He].
  apply app_same_len in He; [|apply len8_inj; assumption]. destruct He as [-> He].
  apply len8_app_inj in He. destruct He as [_ ->]. auto.
Qed.

(** Deux domaines distincts ne donnent jamais le même message. *)
Theorem domain_separation dom n h o dom' n' h' o' :
  short dom -> short dom' -> dom <> dom' -> message dom n h o <> message dom' n' h' o'.
Proof.
  intros Hd Hd' Hne He. unfold message, header in He. rewrite <- !app_assoc in He.
  apply domain_prefix_inj in He; [|assumption..]. exact (Hne (proj1 He)).
Qed.

(** * Cas fautif : le même encodage sans longueurs *)
Definition message_nolen (dom n h o : bytes) : bytes := dom ++ n ++ h ++ o.

(** Deux domaines distincts, ou deux sorties distinctes, donnent le même message, donc le même tag. *)
Theorem nolen_collision :
  let a := Byte.x01 in let b := Byte.x02 in
  ([a] <> [a; b] /\ message_nolen [a] [b; b] [b] [a] = message_nolen [a; b] [b] [b] [a]) /\
  ([a] <> [b; a] /\ message_nolen [a] [a] [b; b] [a] = message_nolen [a] [a] [b] [b; a]) /\
  (forall k, HMAC k (message_nolen [a] [b; b] [b] [a]) = HMAC k (message_nolen [a; b] [b] [b] [a])).
Proof. cbv zeta. repeat split; discriminate. Qed.

(** Les mêmes champs, avec longueurs, donnent des messages distincts. *)
Example message_no_collision :
  let a := Byte.x01 in let b := Byte.x02 in
  message [a] [b; b] [b] [a] <> message [a; b] [b] [b] [a] /\
  message [a] [a] [b; b] [a] <> message [a] [a] [b] [b; a].
Proof. cbv zeta. split; vm_compute; discriminate. Qed.

Print Assumptions SHA512_spec.
Print Assumptions HMAC_spec.
Print Assumptions message_inj.
Print Assumptions domain_separation.
Print Assumptions nolen_collision.
Print Assumptions message_no_collision.
