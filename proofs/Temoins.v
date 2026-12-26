(** Témoins et contre-exemples : une exécution honnête est acceptée ; chaque garantie retirée donne une
    acceptation sans que le programme attendu ait tourné pendant la session. *)
From Stdlib Require Import List PeanoNat ZArith.
From Stdlib Require Strings.Byte.
From Attest Require Import Protocole.
Import ListNotations.

(** Octets écrits en décimal ; les programmes de l'exemple sont aussi des octets. *)
Definition b (n : nat) : byte := match Byte.of_nat n with Some x => x | None => Byte.x00 end.
Definition succ (x : byte) : byte := b (S (Byte.to_nat x)).
Declare Scope octet_scope.
Definition octet_of_Z (z : Z) : option byte := if Z.ltb z 0 then None else Byte.of_N (Z.to_N z).
Definition octet_to_Z (x : byte) : Z := Z.of_N (Byte.to_N x).
Number Notation Byte.byte octet_of_Z octet_to_Z : octet_scope.
Open Scope octet_scope.

(** Le programme [p] a pour empreinte [[p]] et pour sortie [[p + 1]] ; le vérificateur attend le programme 1.
    Le MAC est « idéal » : le tag est le message ; c'est [Unforgeable] qui interdit de le fabriquer. *)
Definition demo : sys :=
  Sys byte Byte.byte_eq_dec bytes (fun p => [p]) (fun p o => o = [succ p]) (fun m => m) [0] (fun k => [b k]) 1%nat 1%nat 1%nat
      (fun _ => eq_refl) (fun _ => eq_refl) 1.

Definition ev := event (Prog demo) (Tag demo).
Definition R (n h o : bytes) : report := Report n h o.
Definition T (r : report) : bytes := mac demo (encode demo r).
Definition ran (p : byte) (n : bytes) : ev := ERun p (R n [p] [succ p]) (T (R n [p] [succ p])).

(** * Exécution honnête *)
Lemma demo_honest :
  let r := R [7] [1] [2] in
  let t : list ev := [EChallenge [7]; ELoad 1 [7]; ran 1 [7]; EAccept r (T r)] in
  (exists st, reach demo good t st) /\ Unforgeable demo t /\ Unpredictable demo t.
Proof. exact (honest_run_accepted demo [7] [2] eq_refl eq_refl). Qed.

(** * Refus par le vérificateur complet, quel que soit le passé *)
Lemma accept_checks (K : sys) t r tg st : reach K good (t ++ [EAccept r tg]) st ->
  tg = mac K (encode K r) /\ rmeas r = H K (p0 K).
Proof.
  intros HR. apply reach_last in HR. destruct HR as (st0 & _ & Hs).
  inversion Hs; subst. auto.
Qed.

(** Sortie modifiée dans le rapport, tag honnête conservé. *)
Theorem modified_output_rejected (t : list ev) st :
  ~ reach demo good (t ++ [EAccept (R [7] [1] [9]) (T (R [7] [1] [2]))]) st.
Proof. intros HR. apply accept_checks in HR. destruct HR as [Ht _]. discriminate Ht. Qed.

(** Autre programme, rapport honnête de ce programme. *)
Theorem other_program_rejected (t : list ev) st :
  ~ reach demo good (t ++ [EAccept (R [7] [2] [3]) (T (R [7] [2] [3]))]) st.
Proof. intros HR. apply accept_checks in HR. destruct HR as [_ Hm]. discriminate Hm. Qed.

(** Rapport d'une session précédente, présenté au défi suivant. *)
Theorem replayed_report_rejected st :
  let r := R [7] [1] [2] in
  ~ reach demo good ([EChallenge [7]; ELoad 1 [7]; ran 1 [7]; EAccept r (T r); EChallenge [8]]
                     ++ [EAccept r (T r)]) st.
Proof.
  cbv zeta. cbn [app]. intros HR.
  match type of HR with reach _ _ [?a; ?b; ?c; ?d; ?e; ?f] _ =>
    change (reach demo good (((((([] ++ [a]) ++ [b]) ++ [c]) ++ [d]) ++ [e]) ++ [f]) st) in HR end.
  repeat match type of HR with
         | reach _ _ (_ ++ [_]) _ =>
             apply reach_last in HR; let s0 := fresh "s" in let Hs := fresh "Hs" in destruct HR as (s0 & HR & Hs)
         end.
  inversion HR; [|match goal with Hx : _ ++ [_] = [] |- _ => destruct (app_cons_not_nil _ _ _ (eq_sym Hx)) end].
  subst.
  repeat match goal with Hx : step _ _ _ _ _ |- _ => inversion Hx; clear Hx; subst end.
  cbn in *. intuition (subst; try discriminate).
  destruct (bytes_dec [7] [7]) as [_ | Hne]; [destruct H | congruence].
Qed.

(** * Contre-exemples : chaque garantie retirée casse le théorème *)

(** Le rapport est accepté alors que le programme attendu n'a pas tourné pendant la session [[7]]. *)
Definition accepted_without_run (v : variant) (t0 t2 : list ev) (r : report) (tg : bytes) : Prop :=
  (exists st, reach demo v (t0 ++ EChallenge [7] :: t2 ++ [EAccept r tg]) st) /\
  Forall (fun e : ev => keeps demo [7] e) t2 /\
  (forall p r' tg', In (ERun p r' tg') t2 -> p <> 1).

Ltac run := eexists; apply reach_of_steps; cbn [app];
  repeat (eapply ss_cons;
    [ first
        [ apply s_challenge; reflexivity
        | apply s_load; solve [ intros; reflexivity | intros; discriminate ]
        | eapply s_tamper; reflexivity
        | apply s_run; reflexivity
        | apply (s_accept demo _ [7]);
          [ cbn; auto | solve [ intros; reflexivity | intros; discriminate ]
          | solve [ intros; reflexivity | intros; discriminate ]
          | solve [ intros; reflexivity | intros; discriminate ] ] ]
    | cbn ]);
  apply ss_nil.
Ltac keep := repeat constructor; intros ? ? Hx; discriminate Hx.
Ltac other_runs := intros ? ? ? Hin; cbn in Hin;
  repeat (destruct Hin as [Hin | Hin]; [ try discriminate Hin; injection Hin as <- _ _; discriminate | ]);
  destruct Hin.
Ltac unforge := intros ? ? ? Heq; splits Heq; try discriminate;
  injection Heq; intros; subst; cbn in *; try discriminate;
  first [ exists 1, (R [7] [1] [2]); split; [cbn; auto 9 | reflexivity]
        | exists 1, (R [0] [1] [2]); split; [cbn; auto 9 | reflexivity]
        | exists 2, (R [7] [2] [3]); split; [cbn; auto 9 | reflexivity]
        | exists 2, (R [7] [1] [3]); split; [cbn; auto 9 | reflexivity]
        | exists 2, (R [7; 1; 3] [2] [3]); split; [cbn; auto 9 | reflexivity] ].
Ltac unpred := intros ? ? ? Heq ? Hin; splits Heq; try discriminate;
  injection Heq; intros; subst; cbn in Hin;
  repeat (destruct Hin as [Hin | Hin]; [ discriminate Hin | ]); destruct Hin.
Ltac attack := cbv zeta; split; [split; [run | split; [keep | other_runs]] | split; [unforge | unpred]].

(** 1. Nonce non comparé : un ancien rapport est rejoué pendant que la machine exécute le programme 2. *)
Theorem no_nonce_replay :
  let t0 := [EChallenge [0]; ELoad 1 [0]; ran 1 [0]] in let t2 := [ELoad 2 [7]; ran 2 [7]] in
  let r := R [0] [1] [2] in let t := t0 ++ EChallenge [7] :: t2 ++ [EAccept r (T r)] in
  accepted_without_run (Variant false true true false false) t0 t2 r (T r) /\
  Unforgeable demo t /\ Unpredictable demo t.
Proof. attack. Qed.

(** 2. Nonce prévisible (protocole complet) : le rapport est obtenu avant le défi. *)
Theorem predictable_nonce_replay :
  let t0 := [ELoad 1 [7]; ran 1 [7]] in let t2 := [ELoad 2 [7]; ran 2 [7]] in
  let r := R [7] [1] [2] in let t := t0 ++ EChallenge [7] :: t2 ++ [EAccept r (T r)] in
  accepted_without_run good t0 t2 r (T r) /\ Unforgeable demo t /\ ~ Unpredictable demo t.
Proof.
  cbv zeta. split; [split; [run | split; [keep | other_runs]] | split; [unforge | ]].
  intros HF. apply (HF [ELoad 1 [7]; ran 1 [7]] [7]
                       [ELoad 2 [7]; ran 2 [7]; EAccept (R [7] [1] [2]) (T (R [7] [1] [2]))] eq_refl 1).
  left. reflexivity.
Qed.

(** 3. MAC forgeable (protocole complet) : le rapport et son tag sont fabriqués. *)
Theorem forged_tag :
  let t2 := [ELoad 2 [7]; ran 2 [7]] in
  let r := R [7] [1] [2] in let t := EChallenge [7] :: t2 ++ [EAccept r (T r)] in
  accepted_without_run good [] t2 r (T r) /\ Unpredictable demo t /\ ~ Unforgeable demo t.
Proof.
  cbv zeta. split; [split; [run | split; [keep | other_runs]] | split; [unpred | ]].
  intros HU. destruct (HU [EChallenge [7]; ELoad 2 [7]; ran 2 [7]] (R [7] [1] [2]) [] eq_refl)
    as (p & r' & Hin & He).
  cbn in Hin. repeat (destruct Hin as [Hin | Hin]; [try discriminate Hin | ]); try destruct Hin.
Qed.

(** 4. Tag non vérifié : la sortie du rapport est modifiée en transit. *)
Theorem no_tag_modified_output :
  let t2 := [ELoad 1 [7]; ran 1 [7]] in
  let r := R [7] [1] [9] in let tg := T (R [7] [1] [2]) in
  let t : list ev := EChallenge [7] :: t2 ++ [EAccept r tg] in
  (exists st, reach demo (Variant true true false false false) t st) /\
  ~ Exec demo 1 (rout r) /\ Unforgeable demo t /\ Unpredictable demo t.
Proof.
  cbv zeta. split; [run | split; [intros He; discriminate He | split; [ | unpred]]].
  intros ? ? ? Heq. splits Heq; try discriminate.
  injection Heq; intros; subst; cbn in *; discriminate.
Qed.

(** 5. Empreinte non comparée : un autre programme tourne et son rapport est accepté. *)
Theorem no_meas_other_program :
  let t2 := [ELoad 2 [7]; ran 2 [7]] in
  let r := R [7] [2] [3] in let t := EChallenge [7] :: t2 ++ [EAccept r (T r)] in
  accepted_without_run (Variant true false true false false) [] t2 r (T r) /\
  Unforgeable demo t /\ Unpredictable demo t.
Proof. attack. Qed.

(** 6. Code modifié après la mesure : l'empreinte est celle du programme 1, c'est le programme 2 qui tourne. *)
Theorem late_write_attack :
  let t2 : list ev := [ELoad 1 [7]; ETamper 2; ERun 2 (R [7] [1] [3]) (T (R [7] [1] [3]))] in
  let r := R [7] [1] [3] in let t := EChallenge [7] :: t2 ++ [EAccept r (T r)] in
  accepted_without_run (Variant true true true true false) [] t2 r (T r) /\
  Unforgeable demo t /\ Unpredictable demo t.
Proof. attack. Qed.

(** 7. Nonce de largeur libre côté machine : le même message se découpe de deux façons.
    Le programme 2, chargé avec le « nonce » [[7; 1; 3]], produit le tag d'un rapport du programme 1. *)
Theorem var_width_splice :
  let t2 : list ev := [ELoad 2 [7; 1; 3]; ran 2 [7; 1; 3]] in
  let r := R [7] [1] [2; 1; 3] in let t := EChallenge [7] :: t2 ++ [EAccept r (T r)] in
  accepted_without_run (Variant true true true false true) [] t2 r (T r) /\
  Unforgeable demo t /\ Unpredictable demo t.
Proof. attack. Qed.

(** 8. Collision sur l'empreinte : la seconde branche du corollaire ne peut pas être supprimée. *)
Definition demo_coll : sys :=
  Sys byte Byte.byte_eq_dec bytes (fun _ => [1]) (fun p o => o = [succ p]) (fun m => m) [0] (fun k => [b k]) 1%nat 1%nat 1%nat
      (fun _ => eq_refl) (fun _ => eq_refl) 1.

Theorem collision_other_program :
  let r := R [7] [1] [3] in let tg := mac demo_coll (encode demo_coll r) in
  let t : list (event (Prog demo_coll) (Tag demo_coll)) :=
    [EChallenge [7]; ELoad 2 [7]; ERun 2 r tg; EAccept r tg] in
  (exists st, reach demo_coll good t st) /\ Unforgeable demo_coll t /\ Unpredictable demo_coll t /\
  ~ Exec demo_coll (p0 demo_coll) (rout r) /\ Collision demo_coll.
Proof.
  cbv zeta. split; [ | split; [ | split; [ | split]]].
  - eexists. apply reach_of_steps.
    eapply ss_cons; [apply s_challenge; reflexivity|].
    eapply ss_cons; [apply s_load; intros; reflexivity|].
    eapply ss_cons; [apply s_run; reflexivity|].
    eapply ss_cons; [apply (s_accept demo_coll good [7]); [cbn; auto | | |]; intros; reflexivity|].
    apply ss_nil.
  - intros ? ? ? Heq. splits Heq; try discriminate. injection Heq; intros; subst.
    exists 2, (R [7] [1] [3]). split; [cbn; auto | reflexivity].
  - intros ? ? ? Heq ? Hin. splits Heq; try discriminate. exact Hin.
  - intros He. discriminate He.
  - exists 2. split; [discriminate | reflexivity].
Qed.

Print Assumptions encode_inj.
Print Assumptions accepted_authenticated_ran.
Print Assumptions accepted_ran_or_forgery.
Print Assumptions unforgeable_not_invariant.
Print Assumptions accepted_report_ran.
Print Assumptions accepted_report_ran_p0.
Print Assumptions accepted_once.
Print Assumptions honest_run_accepted.
Print Assumptions demo_honest.
Print Assumptions modified_output_rejected.
Print Assumptions other_program_rejected.
Print Assumptions replayed_report_rejected.
Print Assumptions no_nonce_replay.
Print Assumptions predictable_nonce_replay.
Print Assumptions forged_tag.
Print Assumptions no_tag_modified_output.
Print Assumptions no_meas_other_program.
Print Assumptions late_write_attack.
Print Assumptions var_width_splice.
Print Assumptions collision_other_program.
