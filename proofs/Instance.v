(** Le protocole avec des fonctions concrètes : empreinte SHA-512 de l'image du programme, tag HMAC-SHA-512,
    message encodé par [Encodage.message].

    La sécurité de HMAC et de SHA-512 n'est pas démontrée : falsification et collision sont des branches de la
    conclusion.  Comme les tags ont une largeur fixe, des collisions existent ([hmac_collision]). *)
From Stdlib Require Import ZArith List Lia PeanoNat.
From Stdlib Require FinFun Strings.Byte.
From Attest Require Hex.
From Attest Require Import Protocole Encodage.
Import ListNotations.

(** * Comptage *)
Lemma pigeonhole {A B} (Bdec : forall x y : B, {x = y} + {x <> y}) (f : A -> B) (l : list A) :
  forall u, NoDup l -> (forall x, In x l -> In (f x) u) -> length u < length l ->
  exists x y, In x l /\ In y l /\ x <> y /\ f x = f y.
Proof.
  induction l as [|a l IH]; intros u Hnd Hin Hlt; [cbn in Hlt; lia|].
  inversion Hnd as [|? ? Hna Hnd']; subst.
  destruct (in_dec Bdec (f a) (map f l)) as [Hy | Hn].
  - apply in_map_iff in Hy. destruct Hy as (x & Hx & Hxl). exists a, x.
    repeat split; [left; reflexivity | right; exact Hxl | intros ->; contradiction | auto].
  - destruct (IH (remove Bdec (f a) u) Hnd') as (x & y & Hx & Hy & Hne & He).
    + intros x Hx. apply in_in_remove; [|apply Hin; right; exact Hx].
      intros He. apply Hn. rewrite <- He. apply in_map. exact Hx.
    + pose proof (remove_length_lt Bdec u (f a) (Hin a (or_introl eq_refl))). cbn in Hlt. lia.
    + exists x, y. repeat split; auto; right; assumption.
Qed.

Definition all_bytes : bytes := nodup Byte.byte_eq_dec (map bz (map Z.of_nat (seq 0 256))).
Lemma all_bytes_length : length all_bytes = 256.
Proof. vm_compute. reflexivity. Qed.
Lemma all_bytes_in x : In x all_bytes.
Proof.
  unfold all_bytes. apply nodup_In, in_map_iff. exists (zb x). split; [apply bz_zb|].
  pose proof (zb_octet x) as Hx. unfold Hmac.octet in Hx.
  apply in_map_iff. exists (Z.to_nat (zb x)). split; [lia | apply in_seq; lia].
Qed.

(** Toutes les chaînes de [n] octets. *)
Fixpoint strings (n : nat) : list bytes :=
  match n with
  | O => [[]]
  | S m => map (fun p => fst p :: snd p) (list_prod all_bytes (strings m))
  end.

Lemma strings_length n : length (strings n) = 256 ^ n.
Proof.
  induction n as [|n IH]; [reflexivity|]. cbn [strings].
  rewrite length_map, length_prod, all_bytes_length, IH, Nat.pow_succ_r'. reflexivity.
Qed.

Lemma strings_in n : forall x, In x (strings n) <-> length x = n.
Proof.
  induction n as [|n IH]; intros x; cbn [strings].
  - split; [intros [<- | []]; reflexivity | intros Hx; destruct x; [left; reflexivity | discriminate Hx]].
  - rewrite in_map_iff. split.
    + intros ([a y] & <- & Hin). apply in_prod_iff in Hin. cbn. f_equal. apply IH, Hin.
    + destruct x as [|a x]; [discriminate|]. intros Hx. injection Hx as Hx. exists (a, x).
      split; [reflexivity|]. apply in_prod; [apply all_bytes_in | apply IH; exact Hx].
Qed.

Lemma NoDup_prod {A B} (l : list A) (l' : list B) : NoDup l -> NoDup l' -> NoDup (list_prod l l').
Proof.
  intros Hl Hl'. induction Hl as [|a l Hna Hl IH]; cbn; [constructor|].
  apply NoDup_app.
  - apply Finite.Injective_map_NoDup; [|exact Hl']. intros x y He. injection He. auto.
  - exact IH.
  - intros [x y] H1 H2. apply in_map_iff in H1. destruct H1 as (z & Hz & _). injection Hz as <- _.
    apply in_prod_iff in H2. apply Hna, H2.
Qed.

Lemma strings_NoDup n : NoDup (strings n).
Proof.
  induction n as [|n IH]; cbn [strings]; [constructor; [intros [] | constructor]|].
  apply Finite.Injective_map_NoDup.
  - intros [a x] [a' x'] He. cbn in He. injection He as -> ->. reflexivity.
  - apply NoDup_prod; [apply NoDup_nodup | exact IH].
Qed.

(** Largeurs quelconques : énoncé sur des variables, pour ne jamais déplier [strings 65]. *)
Lemma width_collision (f : bytes -> bytes) k k' : k < k' -> (forall x, length (f x) = k) ->
  exists x y, length x = k' /\ length y = k' /\ x <> y /\ f x = f y.
Proof.
  intros Hk Hf. destruct (pigeonhole bytes_dec f (strings k') (strings k)) as (x & y & Hx & Hy & Hne & He).
  - apply strings_NoDup.
  - intros x _. apply strings_in, Hf.
  - rewrite !strings_length. apply Nat.pow_lt_mono_r; lia.
  - exists x, y. exact (conj (proj1 (strings_in k' x) Hx) (conj (proj1 (strings_in k' y) Hy) (conj Hne He))).
Qed.

(** Toute fonction à valeurs dans 64 octets a une collision parmi les entrées de 65 octets. *)
Lemma fixed_width_collision (f : bytes -> bytes) : (forall x, length (f x) = 64) ->
  exists x y, length x = 65 /\ length y = 65 /\ x <> y /\ f x = f y.
Proof. exact (width_collision f 64 65 (Nat.lt_succ_diag_r 64)). Qed.

Section Instance.
  Variable key : bytes.                    (* clé de la machine *)
  Variable dom : bytes.                    (* domaine de l'attestation *)
  Variable nl : nat.                       (* largeur du nonce *)
  Variable Ex : bytes -> bytes -> Prop.    (* image du programme, sortie *)
  Variable image : bytes.                  (* image attendue *)

  Definition attest : sys :=
    Sys bytes bytes_dec bytes SHA512 Ex (HMAC key) (header dom nl 64) len8 nl 64 8
        SHA512_length len8_length image.
  Abbreviation ev := (event (Prog attest) (Tag attest)).

  (** Le message du modèle est [message], donc injectif et propre au domaine. *)
  Lemma encode_message r : length (rnonce r) = nl -> length (rmeas r) = 64 ->
    encode attest r = message dom (rnonce r) (rmeas r) (rout r).
  Proof. intros Hn Hm. unfold message. rewrite Hn, Hm. reflexivity. Qed.

  (** Message d'un autre usage de la même clé : préfixé par la longueur d'un autre domaine, suite quelconque. *)
  Definition Foreign (m : bytes) : Prop :=
    exists d x, short d /\ d <> dom /\ m = len8 (length d) ++ d ++ x.

  Lemma encode_not_foreign r : short dom -> ~ Foreign (encode attest r).
  Proof.
    intros Hd (d & x & Hs & Hne & He). unfold encode in He. cbn [domain attest] in He. unfold header in He.
    rewrite <- !app_assoc in He. apply domain_prefix_inj in He; [|assumption..]. exact (Hne (eq_sym (proj1 He))).
  Qed.

  (** Signature du même domaine avec un nonce d'une autre largeur que [nl] : le code ne contrôle pas la largeur. *)
  Definition AutreLargeur (m : bytes) : Prop :=
    exists n h o, short n /\ short h /\ length n <> nl /\ m = message dom n h o.

  (** Un rapport accepté porte un nonce et une empreinte des largeurs du modèle. *)
  Lemma accepted_message t1 r tg st : reach attest good (t1 ++ [EAccept r tg]) st ->
    encode attest r = message dom (rnonce r) (rmeas r) (rout r) /\
    length (rnonce r) = nl /\ length (rmeas r) = 64.
  Proof.
    intros HR. apply reach_last in HR. destruct HR as (s0 & HR & Hs).
    inversion Hs as [| | | |n r0 t0' st1 Hin Hn Hme Ht]; subst.
    destruct (reach_pending attest good _ _ eq_refl HR _ Hin) as (Hl & _).
    assert (Hln : length (rnonce r) = nl) by (rewrite (Hn eq_refl); exact Hl).
    assert (Hlh : length (rmeas r) = 64) by (rewrite (Hme eq_refl); apply SHA512_length).
    split; [apply encode_message; assumption | split; assumption].
  Qed.

  (** Forme générale : le message du rapport accepté n'est pas dans [others]. *)
  Lemma ran_or_forgery_hors (others : list bytes) t1 r tg st :
    short dom ->
    reach attest good (t1 ++ [EAccept r tg]) st -> Unpredictable attest (t1 ++ [EAccept r tg]) ->
    let m := message dom (rnonce r) (rmeas r) (rout r) in
    ~ In m others ->
    tg = HMAC key m /\
    ((~ Authenticated attest t1 m /\ ~ In m others) \/
     (exists q, q <> image /\ SHA512 q = SHA512 image /\
      exists t0 a b c,
        t1 = t0 ++ EChallenge (rnonce r) :: a ++ ELoad q (rnonce r) :: b ++ ERun q r tg :: c /\
        Forall (keeps attest (rnonce r)) (a ++ ELoad q (rnonce r) :: b ++ ERun q r tg :: c) /\
        Ex q (rout r)) \/
     exists t0 a b c,
       t1 = t0 ++ EChallenge (rnonce r) :: a ++ ELoad image (rnonce r) :: b ++ ERun image r tg :: c /\
       Forall (keeps attest (rnonce r)) (a ++ ELoad image (rnonce r) :: b ++ ERun image r tg :: c) /\
       Ex image (rout r)).
  Proof.
    intros Hd HR HF m Ho.
    destruct (accepted_message _ _ _ _ HR) as (Hm & _). fold m in Hm.
    destruct (accepted_ran_or_forgery attest _ _ _ _ HR HF) as (Ht & Hc). rewrite Hm in Ht, Hc.
    split; [exact Ht|]. destruct Hc as [HA | [HC | HP]]; [left | right; left; exact HC | right; right; exact HP].
    split; [exact HA | exact Ho].
  Qed.

  (** Rapport accepté, clé partagée avec d'autres domaines ([others] : tous les messages authentifiés ailleurs,
      chacun de la forme [long8(dom') ‖ dom' ‖ ...] avec [dom' <> dom], voir [Foreign]).
      Ou bien le tag est une falsification de HMAC-SHA-512 : valide sur un message jamais authentifié, ni par la
      machine, ni dans [others] ; ou bien une autre image de même empreinte SHA-512 a tourné pendant la session ; ou bien cette image a
      tourné pendant la session et a produit la sortie. *)
  Theorem attest_ran_or_forgery (others : list bytes) t1 r tg st :
    short dom -> Forall Foreign others ->
    reach attest good (t1 ++ [EAccept r tg]) st -> Unpredictable attest (t1 ++ [EAccept r tg]) ->
    let m := message dom (rnonce r) (rmeas r) (rout r) in
    tg = HMAC key m /\
    ((~ Authenticated attest t1 m /\ ~ In m others) \/
     (exists q, q <> image /\ SHA512 q = SHA512 image /\
      exists t0 a b c,
        t1 = t0 ++ EChallenge (rnonce r) :: a ++ ELoad q (rnonce r) :: b ++ ERun q r tg :: c /\
        Forall (keeps attest (rnonce r)) (a ++ ELoad q (rnonce r) :: b ++ ERun q r tg :: c) /\
        Ex q (rout r)) \/
     exists t0 a b c,
       t1 = t0 ++ EChallenge (rnonce r) :: a ++ ELoad image (rnonce r) :: b ++ ERun image r tg :: c /\
       Forall (keeps attest (rnonce r)) (a ++ ELoad image (rnonce r) :: b ++ ERun image r tg :: c) /\
       Ex image (rout r)).
  Proof.
    intros Hd Ho HR HF m. apply ran_or_forgery_hors with (st := st); try assumption. fold m. intros Hin.
    rewrite Forall_forall in Ho. apply Ho in Hin.
    destruct (accepted_message _ _ _ _ HR) as (Hm & _). fold m in Hm. rewrite <- Hm in Hin.
    exact (encode_not_foreign r Hd Hin).
  Qed.

  (** [others] peut aussi contenir des signatures du même domaine à nonce d'une autre largeur : le contrôle
      de largeur que fait le modèle à [ELoad] n'a pas à être fait par le code qui signe. *)
  Theorem attest_ran_or_forgery_largeurs (others : list bytes) t1 r tg st :
    short dom -> (Z.of_nat nl < 256 ^ 8)%Z -> Forall (fun m => Foreign m \/ AutreLargeur m) others ->
    reach attest good (t1 ++ [EAccept r tg]) st -> Unpredictable attest (t1 ++ [EAccept r tg]) ->
    let m := message dom (rnonce r) (rmeas r) (rout r) in
    tg = HMAC key m /\
    ((~ Authenticated attest t1 m /\ ~ In m others) \/
     (exists q, q <> image /\ SHA512 q = SHA512 image /\
      exists t0 a b c,
        t1 = t0 ++ EChallenge (rnonce r) :: a ++ ELoad q (rnonce r) :: b ++ ERun q r tg :: c /\
        Forall (keeps attest (rnonce r)) (a ++ ELoad q (rnonce r) :: b ++ ERun q r tg :: c) /\
        Ex q (rout r)) \/
     exists t0 a b c,
       t1 = t0 ++ EChallenge (rnonce r) :: a ++ ELoad image (rnonce r) :: b ++ ERun image r tg :: c /\
       Forall (keeps attest (rnonce r)) (a ++ ELoad image (rnonce r) :: b ++ ERun image r tg :: c) /\
       Ex image (rout r)).
  Proof.
    intros Hd Hnl Ho HR HF m. apply ran_or_forgery_hors with (st := st); try assumption. fold m. intros Hin.
    rewrite Forall_forall in Ho. apply Ho in Hin.
    destruct (accepted_message _ _ _ _ HR) as (Hm & Hln & Hlh). fold m in Hm.
    destruct Hin as [Hf | (n & h & o & Hsn & Hsh & Hne & He)].
    - rewrite <- Hm in Hf. exact (encode_not_foreign r Hd Hf).
    - assert (Hsr : short (rnonce r)) by (unfold short; rewrite Hln; exact Hnl).
      assert (Hsm : short (rmeas r)) by (unfold short; rewrite Hlh; reflexivity).
      apply message_inj in He; try assumption. destruct He as (_ & He & _).
      apply Hne. rewrite <- He. exact Hln.
  Qed.

  (** Sans séparation : un autre usage de la clé authentifie un message du même domaine ; le rapport est accepté,
      rien n'a tourné et la conclusion de [attest_ran_or_forgery] avec [others = [m]] est fausse (même sans la
      clause [keeps]) : la prémisse [Forall Foreign others] est nécessaire. *)
  Theorem same_domain_reuse n o : length n = nl ->
    let r := Report n (SHA512 image) o in
    let m := message dom n (SHA512 image) o in
    let t : list ev := [EChallenge n; EAccept r (HMAC key m)] in
    let t1 : list ev := [EChallenge n] in
    (exists st, reach attest good t st) /\ Unpredictable attest t /\
    (forall p r' tg, ~ In (ERun p r' tg) t) /\
    ~ ((~ Authenticated attest t1 m /\ ~ In m [m]) \/
       (exists q, q <> image /\ SHA512 q = SHA512 image /\
        exists t0 a b c,
          t1 = t0 ++ EChallenge n :: a ++ ELoad q n :: b ++ ERun q r (HMAC key m) :: c /\ Ex q o) \/
       exists t0 a b c,
         t1 = t0 ++ EChallenge n :: a ++ ELoad image n :: b ++ ERun image r (HMAC key m) :: c /\ Ex image o).
  Proof.
    intros Hn r m t t1.
    assert (Hm : m = encode attest r) by (symmetry; apply encode_message; [exact Hn | apply SHA512_length]).
    destruct (unforgeable_not_invariant attest n o Hn) as (HR & HF & _). subst t. rewrite Hm.
    split; [exact HR | split; [exact HF | split]].
    { intros p r' tg [Hx | [Hx | []]]; discriminate Hx. }
    assert (Hno : forall q r' tg (a b c : list ev), t1 <> a ++ b ++ ERun q r' tg :: c).
    { intros q r' tg a b c Heq. assert (Hi : In (ERun q r' tg) t1).
      { rewrite Heq. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
      destruct Hi as [Hx | []]; discriminate Hx. }
    intros [[_ H] | [(q & _ & _ & t0 & a & b & c & H & _) | (t0 & a & b & c & H & _)]].
    - apply H. left. reflexivity.
    - eapply (Hno q r _ (t0 ++ EChallenge n :: a) (ELoad q n :: b) c).
      rewrite H, <- app_assoc. reflexivity.
    - eapply (Hno image r _ (t0 ++ EChallenge n :: a) (ELoad image n :: b) c).
      rewrite H, <- app_assoc. reflexivity.
  Qed.

  (** Session honnête : acceptée, et elle vérifie les deux hypothèses sur la trace. *)
  Theorem attest_honest n o : length n = nl -> Ex image o ->
    let r := Report n (SHA512 image) o in
    let tg := HMAC key (message dom n (SHA512 image) o) in
    let t : list ev := [EChallenge n; ELoad image n; ERun image r tg; EAccept r tg] in
    (exists st, reach attest good t st) /\ Unforgeable attest t /\ Unpredictable attest t.
  Proof.
    intros Hn He r tg t.
    assert (Hm : tg = HMAC key (encode attest r)).
    { unfold tg. f_equal. symmetry. apply encode_message; [exact Hn | apply SHA512_length]. }
    subst t. rewrite Hm. exact (honest_run_accepted attest n o Hn He).
  Qed.

  (** Deux sorties distinctes de 65 octets ont le même tag, pour toute clé et tout nonce. *)
  Theorem hmac_collision n h : exists o o',
    length o = 65 /\ length o' = 65 /\ o <> o' /\ HMAC key (message dom n h o) = HMAC key (message dom n h o').
  Proof. apply (fixed_width_collision (fun o => HMAC key (message dom n h o))). intros o. apply HMAC_length. Qed.

  (** Supposer HMAC injectif serait contradictoire. *)
  Corollary hmac_not_injective : ~ (forall m m', HMAC key m = HMAC key m' -> m = m').
  Proof.
    intros Hi. destruct (fixed_width_collision (HMAC key) (HMAC_length key)) as (x & y & _ & _ & Hne & He).
    exact (Hne (Hi _ _ He)).
  Qed.

  (** Une collision suffit à violer [Unforgeable], même quand chaque tag vient de la machine : la sortie acceptée
      n'est pas celle qui a été produite. *)
  Theorem collision_breaks_unforgeable n : length n = nl -> (forall o, length o = 65 -> Ex image o) ->
    exists o o', o <> o' /\
      let r := Report n (SHA512 image) o in let r' := Report n (SHA512 image) o' in
      let tg := HMAC key (encode attest r) in
      let t : list ev := [EChallenge n; ELoad image n; ERun image r' tg; EAccept r tg] in
      (exists st, reach attest good t st) /\ Unpredictable attest t /\ ~ Unforgeable attest t.
  Proof.
    intros Hn HE. destruct (hmac_collision n (SHA512 image)) as (o & o' & Hl & Hl' & Hne & He).
    exists o, o'. split; [exact Hne|]. intros r r' tg t.
    assert (Hr : encode attest r = message dom n (SHA512 image) o)
      by (apply encode_message; [exact Hn | apply SHA512_length]).
    assert (Hr' : encode attest r' = message dom n (SHA512 image) o')
      by (apply encode_message; [exact Hn | apply SHA512_length]).
    assert (Ht : tg = HMAC key (encode attest r')) by (unfold tg; rewrite Hr, Hr'; exact He).
    split; [|split].
    - eexists. apply reach_of_steps.
      eapply ss_cons; [apply s_challenge; exact Hn|].
      eapply ss_cons; [apply s_load; intros _; exact Hn|].
      eapply ss_cons; [rewrite Ht; apply (s_run attest good image (SHA512 image) n o');
                       [reflexivity | apply HE; exact Hl']|].
      eapply ss_cons; [apply (s_accept attest good n); [left; reflexivity | | |]; reflexivity|apply ss_nil].
    - intros t1 m t2 Heq q Hin. subst t. splits Heq; try discriminate. exact Hin.
    - intros HU. destruct (HU [EChallenge n; ELoad image n; ERun image r' tg] r [] eq_refl) as (p & r2 & Hin & Henc).
      destruct Hin as [Hx | [Hx | [Hx | []]]]; try discriminate Hx. assert (Hr2 : r2 = r') by (injection Hx; auto).
      rewrite Hr2 in Henc. apply encode_inj in Henc; [|reflexivity..].
      apply (f_equal rout) in Henc. exact (Hne (eq_sym Henc)).
  Qed.

  (** Un tag différent de HMAC sur le message du rapport est refusé, après tout passé. *)
  Lemma bad_tag_refused (t : list ev) r (tg : Tag attest) st :
    tg <> HMAC key (encode attest r) -> ~ reach attest good (t ++ [EAccept r tg]) st.
  Proof.
    intros Hne HR. apply reach_last in HR. destruct HR as (s0 & _ & Hs).
    inversion Hs as [| | | |n r0 t0 s1 Hin Hn Hm Ht]; subst. exact (Hne (Ht eq_refl)).
  Qed.
End Instance.

(** * Exemple calculé *)
Definition of_hex (s : String.string) : bytes := map bz (Hex.hex s).
Definition of_ascii (s : String.string) : bytes := map bz (Hex.ascii_bytes s).
Definition to_hex (x : bytes) : String.string := Hex.bytes_to_hex (map zb x).

Module Exemple.
  Import Strings.String.
  Open Scope string_scope.
  Definition key := of_hex "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f".
  Definition dom := of_ascii "aizelin-attest-v1".
  Definition nonce := of_hex "a0a1a2a3a4a5a6a7a8a9aaabacadaeaf".
  Definition image := of_ascii "programme".
  Definition out := of_ascii "42".
  Definition K := attest key dom 16 (fun p o => p = image /\ o = out) image.
  Definition r := Report nonce (SHA512 image) out.
  Definition tg := HMAC key (message dom nonce (SHA512 image) out).

  (** Valeur obtenue séparément avec le module [hmac] de Python. *)
  Example tag_value : to_hex tg =
    "61f6db3667dae9ea654970d2fca4f333a2d0fa3802378177b78e2a45ad4c0606e98d23d3b41389927dcd3b1abbf516e0b2810f2206a6b86ae49c60a661c4b26e".
  Proof. vm_compute. reflexivity. Qed.

  Example accepted :
    let t : list (event (Prog K) (Tag K)) :=
      [EChallenge nonce; ELoad image nonce; ERun image r tg; EAccept r tg] in
    (exists st, reach K good t st) /\ Unforgeable K t /\ Unpredictable K t.
  Proof. exact (attest_honest key dom 16 _ image nonce out eq_refl (conj eq_refl eq_refl)). Qed.

  (** Différence établie par un booléen calculé dans le but : la conversion reste marquée pour la VM, et [Qed]
      ne recalcule pas HMAC sans elle. *)
  Lemma differ_by_hex (a b : bytes) : String.eqb (to_hex a) (to_hex b) = false -> a <> b.
  Proof. intros Hb ->. rewrite String.eqb_refl in Hb. discriminate Hb. Qed.

  (** Sortie « 43 » avec le tag honnête : refusée après tout passé. *)
  Example modified_output_refused (t : list (event (Prog K) (Tag K))) st :
    ~ reach K good (t ++ [EAccept (Report nonce (SHA512 image) (of_ascii "43")) tg])%list st.
  Proof.
    refine (bad_tag_refused key dom 16 (fun p o => p = image /\ o = out) image t _ tg st _).
    apply differ_by_hex. vm_compute. reflexivity.
  Qed.

  (** Témoins des prémisses de [attest_ran_or_forgery_largeurs] : une signature à nonce d'un octet dans
      [others], avec la session honnête. *)
  Definition court := of_hex "a0".

  Example other_width_admitted :
    let m := message dom court (SHA512 image) out in
    Forall (fun x => Foreign dom x \/ AutreLargeur dom 16 x) [m] /\ m <> message dom nonce (SHA512 image) out.
  Proof.
    cbv zeta. split.
    - constructor; [right|constructor]. exists court, (SHA512 image), out.
      split; [reflexivity|]. split; [unfold short; rewrite SHA512_length; reflexivity|].
      split; [intros He; discriminate He | reflexivity].
    - intros He. apply (f_equal (@List.length _)) in He. unfold message, header in He.
      rewrite !List.length_app, !len8_length, !SHA512_length in He. discriminate He.
  Qed.

  Example other_width_premises :
    let t : list (event (Prog K) (Tag K)) :=
      [EChallenge nonce; ELoad image nonce; ERun image r tg; EAccept r tg] in
    (exists st, reach K good t st) /\ Unpredictable K t /\ short dom /\ (Z.of_nat 16 < 256 ^ 8)%Z /\
    Forall (fun x => Foreign dom x \/ AutreLargeur dom 16 x) [message dom court (SHA512 image) out].
  Proof.
    destruct accepted as (HR & _ & HU).
    exact (conj HR (conj HU (conj eq_refl (conj eq_refl (proj1 other_width_admitted))))).
  Qed.

  (** Autre domaine, mêmes champs : autre tag. *)
  Example other_domain_other_tag :
    HMAC key (message (of_ascii "aizelin-attest-v2") nonce (SHA512 image) out) <> tg.
  Proof. apply differ_by_hex. vm_compute. reflexivity. Qed.
End Exemple.

Print Assumptions encode_message.
Print Assumptions attest_ran_or_forgery.
Print Assumptions attest_ran_or_forgery_largeurs.
Print Assumptions same_domain_reuse.
Print Assumptions attest_honest.
Print Assumptions hmac_collision.
Print Assumptions hmac_not_injective.
Print Assumptions collision_breaks_unforgeable.
Print Assumptions bad_tag_refused.
Print Assumptions Exemple.tag_value.
Print Assumptions Exemple.accepted.
Print Assumptions Exemple.modified_output_refused.
Print Assumptions Exemple.other_domain_other_tag.
Print Assumptions Exemple.other_width_admitted.
Print Assumptions Exemple.other_width_premises.
