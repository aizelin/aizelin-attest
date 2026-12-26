(** Modèle abstrait d'un protocole d'attestation entre un vérificateur et une machine.

    Aucun axiome.  L'inforgeabilité du MAC ([Unforgeable]) et l'imprévisibilité du nonce ([Unpredictable]) sont des
    prémisses des théorèmes, portant sur la trace.  L'attaquant choisit librement le programme chargé, le nonce
    fourni à la machine et le couple (rapport, tag) remis au vérificateur : rejeu et modification sont compris.
    Ce que la machine doit garantir est écrit dans [step] ; aucun lien avec un processeur n'est prouvé ici. *)
From Stdlib Require Import List PeanoNat.
From Stdlib Require Strings.Byte.
Import ListNotations.

(** * Messages *)

(** Un octet est un [byte] : 256 valeurs. *)
Notation byte := Byte.byte.
Definition bytes := list byte.
Definition bytes_dec : forall a b : bytes, {a = b} + {a <> b} := list_eq_dec Byte.byte_eq_dec.

Record report := Report { rnonce : bytes; rmeas : bytes; rout : bytes }.

Record sys := Sys {
  Prog : Type;
  prog_dec : forall p q : Prog, {p = q} + {p <> q};
  Tag : Type;
  H : Prog -> bytes;                 (* empreinte du programme *)
  Exec : Prog -> bytes -> Prop;      (* ce que la machine calcule *)
  mac : bytes -> Tag;                (* MAC sous la clé de la machine *)
  domain : bytes;                    (* préfixe de domaine *)
  lenb : nat -> bytes;               (* encodage d'une longueur, de largeur fixe *)
  NL : nat;                          (* largeur du nonce *)
  HL : nat;                          (* largeur de l'empreinte *)
  LL : nat;                          (* largeur du champ longueur *)
  H_len : forall p, length (H p) = HL;
  lenb_len : forall k, length (lenb k) = LL;
  p0 : Prog }.                       (* programme attendu par le vérificateur *)

(** domaine ‖ nonce ‖ empreinte ‖ longueur ‖ sortie *)
Definition encode (K : sys) (r : report) : bytes :=
  domain K ++ rnonce r ++ rmeas r ++ lenb K (length (rout r)) ++ rout r.

Lemma app_same_len {A} (a a' b b' : list A) : length a = length a' -> a ++ b = a' ++ b' -> a = a' /\ b = b'.
Proof.
  revert a'. induction a as [|x a IH]; intros [|y a'] Hl He; try discriminate; cbn in *; auto.
  injection He as -> He. injection Hl as Hl. destruct (IH _ Hl He) as [-> ->]. auto.
Qed.

Lemma encode_inj K r r' :
  length (rnonce r) = length (rnonce r') -> length (rmeas r) = length (rmeas r') ->
  encode K r = encode K r' -> r = r'.
Proof.
  destruct r as [n m o], r' as [n' m' o']. unfold encode. cbn [rnonce rmeas rout]. intros Hn Hm He.
  apply app_inv_head in He. apply app_same_len in He; [|exact Hn]. destruct He as [-> He].
  apply app_same_len in He; [|exact Hm]. destruct He as [-> He].
  apply app_same_len in He; [|rewrite !lenb_len; reflexivity]. destruct He as [_ ->]. reflexivity.
Qed.

(** * Événements et machine *)
Inductive event (Prg Tg : Type) :=
| EChallenge (n : bytes)                   (* vérificateur : envoie [n], ouvre une session *)
| ELoad (p : Prg) (n : bytes)              (* attaquant : charge [p], fournit [n] ; la machine mesure *)
| ETamper (p : Prg)                        (* attaquant : remplace le code après la mesure *)
| ERun (p : Prg) (r : report) (t : Tg)     (* machine : exécute [p], émet le rapport et son tag *)
| EAccept (r : report) (t : Tg).           (* vérificateur : accepte ce qu'on lui remet *)
Arguments EChallenge {Prg Tg}. Arguments ELoad {Prg Tg}. Arguments ETamper {Prg Tg}.
Arguments ERun {Prg Tg}. Arguments EAccept {Prg Tg}.

(** Protocole complet ([good]) ; les autres variantes retirent une garantie (voir Temoins.v). *)
Record variant := Variant {
  check_nonce : bool;   (* le vérificateur compare le nonce *)
  check_meas : bool;    (* le vérificateur compare l'empreinte *)
  check_tag : bool;     (* le vérificateur vérifie le tag *)
  late_write : bool;    (* le code peut changer après la mesure *)
  var_width : bool }.   (* la machine accepte un nonce de largeur quelconque *)
Definition good := Variant true true true false false.

(** * Listes *)
Lemma snoc_split {A} (l : list A) e l1 x l2 : l ++ [e] = l1 ++ x :: l2 ->
  (l2 = [] /\ l = l1 /\ e = x) \/ (exists l2', l2 = l2' ++ [e] /\ l = l1 ++ x :: l2').
Proof.
  induction l2 as [|y l2 _] using rev_ind; intros He.
  - apply app_inj_tail in He. destruct He. auto.
  - replace (l1 ++ x :: l2 ++ [y]) with ((l1 ++ x :: l2) ++ [y]) in He by (rewrite <- app_assoc; reflexivity).
    apply app_inj_tail in He. destruct He as [-> ->]. right. eauto.
Qed.

Lemma cons_split {A} (a : A) l t1 x t2 : a :: l = t1 ++ x :: t2 ->
  (t1 = [] /\ x = a /\ t2 = l) \/ (exists t1', t1 = a :: t1' /\ l = t1' ++ x :: t2).
Proof. destruct t1 as [|b t1]; cbn; intros He; injection He as -> ->; eauto. Qed.

(** Si [x] n'est pas dans [l0], son occurrence vient après le [y] qui suit [l0]. *)
Lemma after_marker {A} (x y : A) l0 l2 l R : l ++ x :: R = l0 ++ y :: l2 -> x <> y -> ~ In x l0 ->
  exists a, l = l0 ++ y :: a /\ l2 = a ++ x :: R.
Proof.
  revert l. induction l0 as [|z l0 IH]; intros l He Hxy Hni; destruct l as [|w l]; cbn in *; injection He.
  - intros _ ->. congruence.
  - intros <- ->. eauto.
  - intros _ ->. exfalso. auto.
  - intros He' ->. destruct (IH _ He' Hxy) as (a & -> & ->); [tauto|]. eauto.
Qed.

(** Si [x] n'est pas après le [y] donné, son occurrence le précède. *)
Lemma before_marker {A} (x y : A) t1 t2 t0 l : t1 ++ x :: t2 = t0 ++ y :: l -> x <> y -> ~ In x l ->
  exists d, t0 = t1 ++ x :: d.
Proof.
  revert t0. induction t1 as [|z t1 IH]; intros [|w t0] He Hxy Hni; cbn in *; injection He.
  - intros _ ->. congruence.
  - intros _ <-. eauto.
  - intros <- _. exfalso. apply Hni, in_or_app. right. left. reflexivity.
  - intros He' <-. destruct (IH _ He' Hxy Hni) as (d & ->). eauto.
Qed.

Section Protocole.
  Variable K : sys.
  Abbreviation ev := (event (Prog K) (Tag K)).
  Abbreviation tag r := (mac K (encode K r)).

  Record state := State { pending : list bytes; loaded : option (Prog K * bytes * bytes) }.
  Definition init := State [] None.

  Inductive step (v : variant) : state -> ev -> state -> Prop :=
  | s_challenge n st : length n = NL K ->
      step v st (EChallenge n) (State (n :: pending st) (loaded st))
  | s_load p n st : (var_width v = false -> length n = NL K) ->
      step v st (ELoad p n) (State (pending st) (Some (p, H K p, n)))
  | s_tamper p p' h n st : late_write v = true -> loaded st = Some (p, h, n) ->
      step v st (ETamper p') (State (pending st) (Some (p', h, n)))
  | s_run p h n o st : loaded st = Some (p, h, n) -> Exec K p o ->
      step v st (ERun p (Report n h o) (tag (Report n h o))) (State (pending st) None)
  | s_accept n r t st : In n (pending st) ->
      (check_nonce v = true -> rnonce r = n) ->
      (check_meas v = true -> rmeas r = H K (p0 K)) ->
      (check_tag v = true -> t = tag r) ->
      step v st (EAccept r t) (State (remove bytes_dec n (pending st)) (loaded st)).

  Inductive reach (v : variant) : list ev -> state -> Prop :=
  | r_nil : reach v [] init
  | r_snoc t st e st' : reach v t st -> step v st e st' -> reach v (t ++ [e]) st'.

  (** * Hypothèses, sur la trace *)

  (** Un tag valide remis au vérificateur porte sur un message que la machine a authentifié auparavant. *)
  Definition Unforgeable (t : list ev) : Prop :=
    forall t1 r t2, t = t1 ++ EAccept r (tag r) :: t2 ->
      exists p r', In (ERun p r' (tag r)) t1 /\ encode K r' = encode K r.

  (** Le nonce d'un défi n'a jamais été fourni à la machine avant le défi. *)
  Definition Unpredictable (t : list ev) : Prop :=
    forall t1 n t2, t = t1 ++ EChallenge n :: t2 -> forall p, ~ In (ELoad p n) t1.

  (** Le message [m] a été authentifié par la machine dans [t]. *)
  Definition Authenticated (t : list ev) (m : bytes) : Prop :=
    exists p r tg, In (ERun p r tg) t /\ encode K r = m.

  Lemma authenticated_dec t m : {Authenticated t m} + {~ Authenticated t m}.
  Proof.
    induction t as [|e t IH].
    - right. intros (p & r & tg & [] & _).
    - destruct IH as [Hy | Hn].
      + left. destruct Hy as (p & r & tg & Hin & He). exists p, r, tg. split; [right; exact Hin | exact He].
      + destruct e as [n | p n | p | p r tg | r tg].
        4: destruct (bytes_dec (encode K r) m) as [He | He];
             [left; exists p, r, tg; split; [left; reflexivity | exact He] |].
        all: right; intros (p' & r' & tg' & [Hx | Hin] & He'); [|apply Hn; exists p', r', tg'; auto].
        all: try discriminate Hx.
        injection Hx as <- <- <-. contradiction.
  Qed.

  Definition Collision : Prop := exists p, p <> p0 K /\ H K p = H K (p0 K).

  (** [e] ne consomme pas la session ouverte avec [n]. *)
  Definition keeps (n : bytes) (e : ev) : Prop := forall r t, e = EAccept r t -> rnonce r <> n.

  (** * Traces *)
  Lemma reach_last v t e st : reach v (t ++ [e]) st -> exists st0, reach v t st0 /\ step v st0 e st.
  Proof.
    intros Hr. remember (t ++ [e]) as u eqn:Hu. destruct Hr as [|t' s0 e' s' H1 H2].
    - destruct t; discriminate.
    - apply app_inj_tail in Hu. destruct Hu as [-> ->]. eauto.
  Qed.

  Lemma reach_prefix v a b st : reach v (a ++ b) st -> exists st0, reach v a st0.
  Proof.
    revert st. induction b as [|e b IH] using rev_ind; intros st Hr.
    - rewrite app_nil_r in Hr. eauto.
    - rewrite app_assoc in Hr. apply reach_last in Hr. destruct Hr as (s0 & Hr & _). eauto.
  Qed.

  Lemma unforgeable_prefix a b : Unforgeable (a ++ b) -> Unforgeable a.
  Proof. intros HU t1 r t2 ->. apply (HU t1 r (t2 ++ b)). rewrite <- app_assoc. reflexivity. Qed.

  Lemma unpredictable_prefix a b : Unpredictable (a ++ b) -> Unpredictable a.
  Proof. intros HU t1 n t2 ->. apply (HU t1 n (t2 ++ b)). rewrite <- app_assoc. reflexivity. Qed.

  (** * Invariants *)
  Definition measured (v : variant) (t : list ev) (p : Prog K) (h n : bytes) : Prop :=
    exists p1, In (ELoad p1 n) t /\ h = H K p1 /\ (late_write v = false -> p = p1) /\
               (var_width v = false -> length n = NL K).

  Lemma reach_loaded v t st : reach v t st -> forall p h n, loaded st = Some (p, h, n) -> measured v t p h n.
  Proof.
    induction 1 as [|t st e st' HR IH Hs]; intros p h n Hld; [discriminate|].
    assert (Hkeep : forall p h n, loaded st = Some (p, h, n) -> measured v (t ++ [e]) p h n).
    { intros pk hk nk Hk. destruct (IH _ _ _ Hk) as (pl & Hin & Hr). exists pl.
      split; [apply in_or_app; auto | exact Hr]. }
    inversion Hs; subst; cbn in Hld.
    - apply Hkeep; exact Hld.
    - injection Hld as <- <- <-. eexists. split; [apply in_or_app; right; left; reflexivity | auto].
    - injection Hld as <- <- <-.
      match goal with Hx : loaded _ = Some _ |- _ => destruct (Hkeep _ _ _ Hx) as (pm & Hin & Hh & _ & Hw) end.
      exists pm. repeat split; auto. congruence.
    - discriminate.
    - apply Hkeep; exact Hld.
  Qed.

  Lemma reach_run v t st : reach v t st -> forall t1 p r tg t2, t = t1 ++ ERun p r tg :: t2 ->
    tg = tag r /\ Exec K p (rout r) /\ measured v t1 p (rmeas r) (rnonce r).
  Proof.
    induction 1 as [|t st e st' HR IH Hs]; intros t1 p r tg t2 Heq.
    - destruct (app_cons_not_nil _ _ _ Heq).
    - apply snoc_split in Heq. destruct Heq as [(_ & -> & ->) | (t2' & _ & Ht)].
      + inversion Hs; subst. cbn [rnonce rmeas rout]. repeat split; auto. eapply reach_loaded; eassumption.
      + exact (IH _ _ _ _ _ Ht).
  Qed.

  Lemma reach_pending v t st : check_nonce v = true -> reach v t st -> forall n, In n (pending st) ->
    length n = NL K /\ exists t0 t2, t = t0 ++ EChallenge n :: t2 /\ Forall (keeps n) t2.
  Proof.
    intros Hc. induction 1 as [|t st e st' HR IH Hs]; intros m Hm; [destruct Hm|].
    assert (Hkeep : keeps m e -> In m (pending st) ->
              length m = NL K /\ exists t0 t2, t ++ [e] = t0 ++ EChallenge m :: t2 /\ Forall (keeps m) t2).
    { intros He Hin. destruct (IH _ Hin) as (Hl & t0 & t2 & -> & HF). split; [exact Hl|].
      exists t0, (t2 ++ [e]). split; [rewrite <- app_assoc; reflexivity | apply Forall_app; auto]. }
    inversion Hs; subst; cbn in Hm.
    - destruct Hm as [<- | Hm].
      + split; [assumption|]. exists t, []. auto.
      + apply Hkeep; [intros ? ? Hx; discriminate Hx | exact Hm].
    - apply Hkeep; [intros ? ? Hx; discriminate Hx | exact Hm].
    - apply Hkeep; [intros ? ? Hx; discriminate Hx | exact Hm].
    - apply Hkeep; [intros ? ? Hx; discriminate Hx | exact Hm].
    - apply in_remove in Hm. destruct Hm as [Hin Hne]. apply Hkeep; [|exact Hin].
      intros r' t' Hx. injection Hx as <- _.
      match goal with Hx : check_nonce v = true -> _ |- _ => rewrite (Hx Hc) end. congruence.
  Qed.

  (** * Sûreté du vérificateur *)

  (** Rapport accepté dont le message a été authentifié par la machine : aucune hypothèse sur [mac]. *)
  Lemma accepted_authenticated_ran t1 r tg st :
    reach good (t1 ++ [EAccept r tg]) st ->
    Authenticated t1 (encode K r) -> Unpredictable (t1 ++ [EAccept r tg]) ->
    tg = tag r /\
    exists p t0 a b c,
      t1 = t0 ++ EChallenge (rnonce r) :: a ++ ELoad p (rnonce r) :: b ++ ERun p r tg :: c /\
      Forall (keeps (rnonce r)) (a ++ ELoad p (rnonce r) :: b ++ ERun p r tg :: c) /\
      H K p = H K (p0 K) /\ Exec K p (rout r).
  Proof.
    intros HR HU HF.
    apply reach_last in HR. destruct HR as (st0 & HR & Hs).
    inversion Hs as [| | | |n r0 t0' st1 Hin Hn Hm Ht]; subst. clear Hs.
    specialize (Hn eq_refl). specialize (Hm eq_refl). specialize (Ht eq_refl). subst n tg.
    split; [reflexivity|].
    destruct (reach_pending good _ _ eq_refl HR _ Hin) as (Hlen & t0 & t2 & Ht1 & Hses).
    destruct HU as (p & r' & tg' & Hrun & Henc).
    apply in_split in Hrun. destruct Hrun as (X & c & HX).
    destruct (reach_run _ _ _ HR _ _ _ _ _ HX) as (Htg & Hex & p1 & Hld & Hme & Hpp & Hw).
    assert (r' = r) as ->.
    { apply (encode_inj K); [| |exact Henc].
      - rewrite (Hw eq_refl), Hlen. reflexivity.
      - rewrite Hme, Hm, !H_len. reflexivity. }
    subst tg'. specialize (Hpp eq_refl). subst p1.
    apply in_split in Hld. destruct Hld as (A & b & ->).
    assert (Hpos : A ++ ELoad p (rnonce r) :: (b ++ ERun p r (tag r) :: c) = t0 ++ EChallenge (rnonce r) :: t2).
    { rewrite <- Ht1, HX, <- app_assoc. reflexivity. }
    apply after_marker in Hpos; [| discriminate |].
    2:{ apply (HF t0 (rnonce r) (t2 ++ [EAccept r (tag r)])). rewrite Ht1, <- app_assoc. reflexivity. }
    destruct Hpos as (a & _ & Ht2). exists p, t0, a, b, c.
    repeat split.
    - rewrite Ht1, Ht2. reflexivity.
    - rewrite <- Ht2. exact Hses.
    - rewrite <- Hme. exact Hm.
    - exact Hex.
  Qed.

  (** Rapport accepté => dans l'ordre : défi [n], chargement d'un [p] avec [n], exécution de [p] produisant la
      sortie du rapport, émission du tag, acceptation ; la session n'est consommée qu'à la fin ; [H p = H p0]. *)
  Theorem accepted_report_ran t1 r tg st :
    reach good (t1 ++ [EAccept r tg]) st ->
    Unforgeable (t1 ++ [EAccept r tg]) -> Unpredictable (t1 ++ [EAccept r tg]) ->
    tg = tag r /\
    exists p t0 a b c,
      t1 = t0 ++ EChallenge (rnonce r) :: a ++ ELoad p (rnonce r) :: b ++ ERun p r tg :: c /\
      Forall (keeps (rnonce r)) (a ++ ELoad p (rnonce r) :: b ++ ERun p r tg :: c) /\
      H K p = H K (p0 K) /\ Exec K p (rout r).
  Proof.
    intros HR HU HF. pose proof HR as HR'. apply reach_last in HR'. destruct HR' as (st0 & _ & Hs).
    inversion Hs as [| | | |n r0 t0' st1 Hin Hn Hm Ht]; subst. specialize (Ht eq_refl). subst tg.
    apply (accepted_authenticated_ran _ _ _ _ HR); [|exact HF].
    destruct (HU t1 r [] eq_refl) as (p & r' & Hrun & Henc). exists p, r', (tag r). auto.
  Qed.

  (** Collision rencontrée dans la session : un programme [p <> p0] de même empreinte que [p0] a été chargé et a
      produit la sortie, sans que le nonce soit consommé avant. La seule existence d'une collision ([Collision]) serait trop faible : elle est vraisemblable
      pour toute empreinte de largeur fixe, quelle que soit la trace. *)
  Definition CollisionRan (t1 : list (event (Prog K) (Tag K))) (r : report) (tg : Tag K) : Prop :=
    exists p, p <> p0 K /\ H K p = H K (p0 K) /\
    exists t0 a b c,
      t1 = t0 ++ EChallenge (rnonce r) :: a ++ ELoad p (rnonce r) :: b ++ ERun p r tg :: c /\
      Forall (keeps (rnonce r)) (a ++ ELoad p (rnonce r) :: b ++ ERun p r tg :: c) /\
      Exec K p (rout r).

  Lemma CollisionRan_Collision t1 r tg : CollisionRan t1 r tg -> Collision.
  Proof. intros (p & Hne & He & _). exists p. auto. Qed.

  (** Sous les mêmes prémisses : collision rencontrée dans la session, ou bien c'est [p0] qui a tourné. *)
  Corollary accepted_report_ran_p0 t1 r tg st :
    reach good (t1 ++ [EAccept r tg]) st ->
    Unforgeable (t1 ++ [EAccept r tg]) -> Unpredictable (t1 ++ [EAccept r tg]) ->
    CollisionRan t1 r tg \/
    exists t0 a b c,
      t1 = t0 ++ EChallenge (rnonce r) :: a ++ ELoad (p0 K) (rnonce r) :: b ++ ERun (p0 K) r tg :: c /\
      Forall (keeps (rnonce r)) (a ++ ELoad (p0 K) (rnonce r) :: b ++ ERun (p0 K) r tg :: c) /\
      Exec K (p0 K) (rout r).
  Proof.
    intros HR HU HF.
    destruct (accepted_report_ran _ _ _ _ HR HU HF) as (_ & p & t0 & a & b & c & H1 & H2 & H3 & H4).
    destruct (prog_dec K p (p0 K)) as [-> | Hne].
    - right. exists t0, a, b, c. auto.
    - left. exists p. split; [exact Hne|]. split; [exact H3|]. exists t0, a, b, c. auto.
  Qed.

  (** Énoncé sans hypothèse sur [mac] : rapport accepté => falsification (tag valide sur un message que la machine
      n'a pas authentifié avant), ou collision rencontrée dans la session, ou bien c'est [p0] qui a tourné. *)
  Theorem accepted_ran_or_forgery t1 r tg st :
    reach good (t1 ++ [EAccept r tg]) st -> Unpredictable (t1 ++ [EAccept r tg]) ->
    tg = tag r /\
    (~ Authenticated t1 (encode K r) \/ CollisionRan t1 r tg \/
     exists t0 a b c,
       t1 = t0 ++ EChallenge (rnonce r) :: a ++ ELoad (p0 K) (rnonce r) :: b ++ ERun (p0 K) r tg :: c /\
       Forall (keeps (rnonce r)) (a ++ ELoad (p0 K) (rnonce r) :: b ++ ERun (p0 K) r tg :: c) /\
       Exec K (p0 K) (rout r)).
  Proof.
    intros HR HF. split.
    { apply reach_last in HR. destruct HR as (st0 & _ & Hs). inversion Hs; subst; auto. }
    destruct (authenticated_dec t1 (encode K r)) as [HA | HA]; [right | left; exact HA].
    destruct (accepted_authenticated_ran _ _ _ _ HR HA HF) as (_ & p & t0 & a & b & c & H1 & H2 & H3 & H4).
    destruct (prog_dec K p (p0 K)) as [-> | Hne].
    - right. exists t0, a, b, c. auto.
    - left. exists p. split; [exact Hne|]. split; [exact H3|]. exists t0, a, b, c. auto.
  Qed.

  (** Un nonce n'est accepté qu'une fois : un rapport rejoué est refusé. *)
  Theorem accepted_once t1 r tg t2 r' tg' st :
    reach good ((t1 ++ EAccept r tg :: t2) ++ [EAccept r' tg']) st ->
    Unforgeable ((t1 ++ EAccept r tg :: t2) ++ [EAccept r' tg']) ->
    Unpredictable ((t1 ++ EAccept r tg :: t2) ++ [EAccept r' tg']) ->
    rnonce r' <> rnonce r.
  Proof.
    intros HR HU HF Heq.
    destruct (accepted_report_ran _ _ _ _ HR HU HF) as (_ & p & t0 & a & b & c & H1 & H2 & _ & _).
    rewrite Heq in H1, H2.
    (* le premier accepté consomme le nonce : il précède le second défi *)
    pose proof H1 as Hsess. apply before_marker in H1; [| discriminate |].
    2:{ intros Hin. rewrite Forall_forall in H2. exact (H2 _ Hin r tg eq_refl eq_refl). }
    destruct H1 as (d & Hd).
    (* la première session avait déjà chargé ce nonce dans la machine *)
    assert (Hsh : (t1 ++ EAccept r tg :: t2) ++ [EAccept r' tg']
                  = (t1 ++ [EAccept r tg]) ++ (t2 ++ [EAccept r' tg'])).
    { repeat (rewrite <- app_assoc; cbn [app]). reflexivity. }
    pose proof HR as HR1. pose proof HU as HU1. pose proof HF as HF1. rewrite Hsh in HR1, HU1, HF1.
    destruct (reach_prefix _ _ _ _ HR1) as (s1 & HR2).
    destruct (accepted_report_ran _ _ _ _ HR2 (unforgeable_prefix _ _ HU1) (unpredictable_prefix _ _ HF1))
      as (_ & q & u0 & a' & b' & c' & Hq & _).
    assert (Hload : In (ELoad q (rnonce r)) t0).
    { rewrite Hd, Hq. apply in_or_app. left. apply in_or_app. right. right.
      apply in_or_app. right. left. reflexivity. }
    refine (HF t0 (rnonce r) (a ++ ELoad p (rnonce r) :: b ++ ERun p r' tg' :: c ++ [EAccept r' tg']) _ q Hload).
    rewrite Hsess. repeat (rewrite <- app_assoc; cbn [app]). reflexivity.
  Qed.

  (** * Exécution honnête *)
  Inductive steps (v : variant) : state -> list ev -> state -> Prop :=
  | ss_nil st : steps v st [] st
  | ss_cons st e st' t st'' : step v st e st' -> steps v st' t st'' -> steps v st (e :: t) st''.

  Lemma reach_steps v t st t' st' : reach v t st -> steps v st t' st' -> reach v (t ++ t') st'.
  Proof.
    intros HR Hs. revert t HR. induction Hs as [|st e st' t' st'' Hs _ IH]; intros t HR.
    - rewrite app_nil_r. exact HR.
    - replace (t ++ e :: t') with ((t ++ [e]) ++ t') by (rewrite <- app_assoc; reflexivity).
      apply IH. exact (r_snoc _ _ _ _ _ HR Hs).
  Qed.

  Lemma reach_of_steps v t st : steps v init t st -> reach v t st.
  Proof. intros Hs. exact (reach_steps v [] init t st (r_nil v) Hs). Qed.
End Protocole.

(** Découpe [littéral = t1 ++ x :: t2] position par position. *)
Ltac splits He :=
  cbn [app] in He;
  lazymatch type of He with
  | [] = _ => exfalso; exact (app_cons_not_nil _ _ _ He)
  | _ :: _ = _ =>
      let t := fresh "t" in let H' := fresh "He" in
      apply cons_split in He; destruct He as [(-> & He & _) | (t & -> & H')]; [ | rename H' into He; splits He ]
  end.

(** Une session honnête avec [p0] est acceptée et vérifie les deux hypothèses. *)
Theorem honest_run_accepted (K : sys) n o :
  length n = NL K -> Exec K (p0 K) o ->
  let r := Report n (H K (p0 K)) o in
  let tg := mac K (encode K r) in
  let t := [EChallenge n; ELoad (p0 K) n; ERun (p0 K) r tg; EAccept r tg] in
  (exists st, reach K good t st) /\ Unforgeable K t /\ Unpredictable K t.
Proof.
  intros Hn He r tg t. split; [|split].
  - eexists. apply reach_of_steps.
    eapply ss_cons; [apply s_challenge; exact Hn|].
    eapply ss_cons; [apply s_load; intros _; exact Hn|].
    eapply ss_cons; [apply s_run; [reflexivity | exact He]|].
    eapply ss_cons; [apply (s_accept K good n)|apply ss_nil].
    + left. reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
  - intros t1 r' t2 Heq. subst t. splits Heq; try discriminate.
    injection Heq as -> _. exists (p0 K), r. split; [cbn; auto | reflexivity].
  - intros t1 m t2 Heq q Hin. subst t. splits Heq; try discriminate.
    exact Hin.
Qed.

(** [Unforgeable] porte sur une trace donnée.  Étendue à toutes les traces accessibles, elle est fausse pour tout
    [mac], même idéal : le modèle laisse l'attaquant présenter n'importe quel tag, donc aussi le bon. *)
Theorem unforgeable_not_invariant (K : sys) n o :
  length n = NL K ->
  let r := Report n (H K (p0 K)) o in
  let t := [EChallenge n; EAccept r (mac K (encode K r))] in
  (exists st, reach K good t st) /\ Unpredictable K t /\ ~ Authenticated K [EChallenge n] (encode K r) /\
  ~ Unforgeable K t.
Proof.
  intros Hn r t. split; [|split; [|split]].
  - eexists. apply reach_of_steps.
    eapply ss_cons; [apply s_challenge; exact Hn|].
    eapply ss_cons; [apply (s_accept K good n); [left; reflexivity | | |]; reflexivity|apply ss_nil].
  - intros t1 m t2 Heq q Hin. subst t. splits Heq; try discriminate. exact Hin.
  - intros (p & r' & tg & [Hx | []] & _). discriminate Hx.
  - intros HU. destruct (HU [EChallenge n] r [] eq_refl) as (p & r' & [Hx | []] & _). discriminate Hx.
Qed.
