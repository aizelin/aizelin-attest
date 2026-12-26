(** [report_ok] fermé sur la table concrète des fonctions (aucune hypothèse d'appelé), raccord au modèle, puis
    témoins : mémoire concrète pour des champs de longueurs quelconques (vides compris), valeurs de l'exemple du
    modèle, et cas fautif (ce tag n'est pas celui de l'encodage sans longueurs). *)
From Stdlib Require Import ZArith List String Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Word.LittleEndianList coqutil.Byte coqutil.Map.Interface.
Require Import bedrock2.Syntax bedrock2.Semantics bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars.
Require Import bedrock2.LeakageSemantics bedrock2.LeakageWeakestPrecondition bedrock2.FE310CSemantics.
Require Import coqutil.Map.OfListWord coqutil.Map.SortedListWord coqutil.Map.SortedListString coqutil.Macros.WithBaseName.
From AizelinSB Require Import Sha512Code Sha512Mem Sha512Sched Sha512Main DiceMain.
From AizelinSB Require Sha512 Sha512Prims Sha512Block Sha512Steps Sha512Round Sha512Fold Sha512Compress Sha512Tail.
From Attest Require Sha512 Hex Hmac Protocole Encodage Instance.
From AizelinHmac Require Import HmacCode HmacMain HmacClosed ReportCode ReportMain.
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

Module P := Attest.Protocole.
Module I := Attest.Instance.

Definition fs_report : list (string * Syntax.func) :=
  fs_hmac ++ &[,put_len8; copy_byte; copy_bytes; report_msg; attest_report].
Definition FR := map.of_list fs_report.

Ltac get := unfold FR; vm_compute; reflexivity.

Lemma r_add64 : Sha512Prims.spec_of_add64 FR. Proof. refine (Sha512Prims.add64_ok FR _); get. Qed.
Lemma r_bsig0 : Sha512Prims.spec_of_bsig0 FR. Proof. refine (Sha512Prims.bsig0_ok FR _); get. Qed.
Lemma r_bsig1 : Sha512Prims.spec_of_bsig1 FR. Proof. refine (Sha512Prims.bsig1_ok FR _); get. Qed.
Lemma r_ssig0 : Sha512Prims.spec_of_ssig0 FR. Proof. refine (Sha512Prims.ssig0_ok FR _); get. Qed.
Lemma r_ssig1 : Sha512Prims.spec_of_ssig1 FR. Proof. refine (Sha512Prims.ssig1_ok FR _); get. Qed.
Lemma r_be32 : Sha512Block.spec_of_be32 FR. Proof. refine (Sha512Block.be32_ok FR _); get. Qed.
Lemma r_put_be32 : Sha512Tail.spec_of_put_be32 FR. Proof. refine (Sha512Tail.put_be32_ok FR _); get. Qed.
Lemma r_pad_step : Sha512Tail.spec_of_pad_step FR. Proof. refine (Sha512Tail.pad_step_ok FR _); get. Qed.
Lemma r_copy_step : Sha512Fold.spec_of_copy_step FR. Proof. refine (Sha512Fold.copy_step_ok FR _); get. Qed.
Lemma r_copy_out : Sha512Tail.spec_of_copy_out FR.
Proof. refine (Sha512Tail.copy_out_ok FR _ r_put_be32 r_put_be32); get. Qed.
Lemma r_blk_step : Sha512Steps.spec_of_blk_step FR. Proof. refine (Sha512Steps.blk_step_ok FR _ r_be32); get. Qed.
Lemma r_sched_step : Sha512Sched.spec_of_sched_step FR.
Proof. refine (Sha512Sched.sched_step_ok FR _ r_ssig1 r_ssig0 r_add64 r_add64 r_add64); get. Qed.
Lemma r_round_step : Sha512Round.spec_of_round_step FR.
Proof. refine (Sha512Round.round_step_ok FR _ r_bsig1 r_add64 r_add64 r_add64 r_add64 r_bsig0 r_add64 r_add64 r_add64); get. Qed.
Lemma r_fold_step : Sha512Fold.spec_of_fold_step FR. Proof. refine (Sha512Fold.fold_step_ok FR _ r_add64); get. Qed.
Lemma r_compress : Sha512Compress.spec_of_compress FR.
Proof. refine (Sha512Compress.compress_ok FR _ r_blk_step r_sched_step r_copy_step r_round_step r_fold_step); get. Qed.
Lemma r_sha512_len : Sha512Main.spec_of_sha512_len FR.
Proof. refine (Sha512Main.sha512_len_ok FR _ r_compress r_pad_step r_put_be32 r_put_be32 r_compress r_copy_out); get. Qed.
Lemma r_xpad_step : spec_of_xpad_step FR. Proof. refine (xpad_step_ok FR _); get. Qed.
Lemma r_hmac : spec_of_hmac_sha512 FR.
Proof. refine (hmac_ok FR _ r_xpad_step r_sha512_len r_xpad_step r_sha512_len); get. Qed.
Lemma r_put_len8 : spec_of_put_len8 FR. Proof. refine (put_len8_ok FR _ r_put_be32); get. Qed.
Lemma r_copy_byte : spec_of_copy_byte FR. Proof. refine (copy_byte_ok FR _); get. Qed.
Lemma r_copy_bytes : spec_of_copy_bytes FR. Proof. refine (copy_bytes_ok FR _ r_copy_byte); get. Qed.
Lemma r_report_msg : spec_of_report_msg FR.
Proof.
  refine (report_msg_ok FR _ r_copy_bytes r_put_len8 r_put_len8 r_copy_bytes r_copy_bytes r_put_len8
            r_copy_bytes); get.
Qed.

(** Le contrat de [attest_report] sur la table [fs_report], sans hypothèse d'appelé. *)
Theorem report_closed : spec_of_attest_report FR.
Proof. refine (report_ok FR _ r_report_msg r_hmac); get. Qed.

(** Le tag écrit est le MAC du modèle sur l'encodage du rapport, pour un nonce de la largeur du modèle. *)
Theorem report_model (d buf ob out kp ws key klen adom dlen an nlen ah ao olen : bits 32)
    (kb dm nc hs ot pre old obuf o0 work : list Init.Byte.byte) (ks : list (bits 32 * bits 32))
    (R : mem32 -> Prop) k t m (nl : nat) (Ex : P.bytes -> P.bytes -> Prop) (image : P.bytes) :
  (array scalar (bits.of_Z 32 4) d [key; klen; adom; dlen; an; nlen; ah; ao; olen] * arr key kb * arr adom dm *
   arr an nc * arr ah hs * arr ao ot * arr buf (pre ++ old) * arr ob obuf * arr out o0 * parr kp ks * arr ws work *
   R)%sep m ->
  Zmod.unsigned klen = Z.of_nat (List.length kb) -> Zmod.unsigned dlen = Z.of_nat (List.length dm) ->
  Zmod.unsigned nlen = Z.of_nat (List.length nc) -> Zmod.unsigned olen = Z.of_nat (List.length ot) ->
  (List.length kb <= 128)%nat -> List.length hs = 64%nat -> List.length pre = 128%nat ->
  List.length old = (96 + List.length dm + List.length nc + List.length ot)%nat ->
  128 + Z.of_nat (List.length old) < 2 ^ 32 -> List.length obuf = 192%nat -> List.length o0 = 64%nat ->
  List.length work = 1024%nat -> List.length ks = 80%nat -> vals ks = AizelinSB.Sha512.K ->
  List.length nc = nl ->
  let S := I.attest kb dm nl Ex image in
  let r := P.Report nc hs ot in
  LeakageWeakestPrecondition.call FR "attest_report" k t m [d; buf; ob; out; kp; ws]
    (fun _ t' m' _ => t' = t /\ exists (pre' tag : P.bytes) R',
       (arr buf (pre' ++ P.encode S r) * arr out tag * R')%sep m' /\ List.length pre' = 128%nat /\
       tag = P.mac S (P.encode S r)).
Proof.
  intros Hm H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 Hnl S r.
  eapply LeakageSemantics.weaken_call.
  - apply (report_closed d buf ob out kp ws key klen adom dlen an nlen ah ao olen kb dm nc hs ot pre old obuf o0
             work ks R k t m).
    repeat split; assumption.
  - cbv beta. intros k' t' m' rets (len & _ & HT & _ & pre' & obuf' & tag & work' & HM & Lpre & _ & _ & _ & _ & Htag).
    split; [exact HT|]. exists pre', tag.
    subst S r. rewrite I.encode_message by (cbn; assumption). cbn [P.rnonce P.rmeas P.rout].
    eexists. split; [ecancel_assumption|]. split; [exact Lpre|exact Htag].
Qed.

(** ---- mémoire concrète ---- *)
Definition wb (w : bits 32) : list Init.Byte.byte := coqutil.Word.LittleEndianList.le_split 4 (Zmod.unsigned w).
Lemma wb_len w : List.length (wb w) = 4%nat.
Proof. apply coqutil.Word.LittleEndianList.length_le_split. Qed.

Lemma wb_scalar (a w : bits 32) : Lift1Prop.iff1 (arr a (wb w)) (scalar32 a w).
Proof.
  etransitivity; [apply (scalar32_of_bytes a (wb w) (wb_len w))|].
  unfold wb. rewrite coqutil.Word.LittleEndianList.le_combine_split.
  change (Z.of_nat 4 * 8) with 32. rewrite Z.mod_small by (pose proof (Zmod.unsigned_pos_bound w); lia).
  rewrite Zmod.of_Z_unsigned. reflexivity.
Qed.

Definition at0 (c : Z) : bits 32 := bits.of_Z 32 c.

Lemma acut c c' (l1 l2 : list Init.Byte.byte) : c' = c + Z.of_nat (List.length l1) ->
  Lift1Prop.iff1 (arr (at0 c) (l1 ++ l2)) (sep (arr (at0 c) l1) (arr (at0 c') l2)).
Proof. intros ->. apply ReportMain.cut2. unfold at0. apply Zmod.of_Z_add. Qed.

Lemma arr_mem (a : bits 32) (bs : list Init.Byte.byte) : Z.of_nat (List.length bs) <= 2 ^ 32 ->
  arr a bs (map.of_list_word_at a bs : mem32).
Proof. intros H. apply (proj2 (array1_iff_eq_of_list_word_at a bs H (map.of_list_word_at a bs))). reflexivity. Qed.

Ltac cut_at c c' t :=
  etransitivity; [apply (acut c c'); t | apply Proper_sep_iff1; [reflexivity|]].

Section Run.
  Variables (kb dm nc hs ot pre old obuf o0 work : list Init.Byte.byte) (ks : list (bits 32 * bits 32)).
  Let nk := Z.of_nat (List.length kb).
  Let nd := Z.of_nat (List.length dm).
  Let nn := Z.of_nat (List.length nc).
  Let no := Z.of_nat (List.length ot).
  Let a_dm := 36 + nk.
  Let a_nc := a_dm + nd.
  Let a_hs := a_nc + nn.
  Let a_ot := a_hs + 64.
  Let a_buf := a_ot + no.
  Let a_ob := a_buf + (128 + (96 + nd + nn + no)).
  Let a_out := a_ob + 192.
  Let a_kp := a_out + 64.
  Let a_ws := a_kp + 640.

  Definition desc : list (bits 32) :=
    [at0 36; bits.of_Z 32 nk; at0 a_dm; bits.of_Z 32 nd; at0 a_nc; bits.of_Z 32 nn; at0 a_hs; at0 a_ot;
     bits.of_Z 32 no].

  Definition content : list Init.Byte.byte :=
    wb (at0 36) ++ (wb (bits.of_Z 32 nk) ++ (wb (at0 a_dm) ++ (wb (bits.of_Z 32 nd) ++ (wb (at0 a_nc) ++
    (wb (bits.of_Z 32 nn) ++ (wb (at0 a_hs) ++ (wb (at0 a_ot) ++ (wb (bits.of_Z 32 no) ++
    (kb ++ (dm ++ (nc ++ (hs ++ (ot ++ ((pre ++ old) ++ (obuf ++ (o0 ++ (of_pairs ks ++ work))))))))))))))))).

  Definition memr : mem32 := map.of_list_word_at (at0 0) content.

  Hypothesis Hh : List.length hs = 64%nat.
  Hypothesis Hbig : nk + nd + nn + no < 2 ^ 30.
  Hypothesis Hpre : List.length pre = 128%nat.
  Hypothesis Hol : List.length old = (96 + List.length dm + List.length nc + List.length ot)%nat.
  Hypothesis Hob : List.length obuf = 192%nat.
  Hypothesis Ho0 : List.length o0 = 64%nat.
  Hypothesis Hw : List.length work = 1024%nat.
  Hypothesis Hks : List.length ks = 80%nat.
  Hypothesis HK : vals ks = AizelinSB.Sha512.K.

  Lemma len_pre_old : Z.of_nat (List.length (pre ++ old)) = 128 + (96 + nd + nn + no).
  Proof. rewrite length_app, Hpre, Hol. unfold nd, nn, no. lia. Qed.
  Lemma len_ks : Z.of_nat (List.length (of_pairs ks)) = 640.
  Proof. rewrite of_pairs_length, Hks. reflexivity. Qed.

  Lemma content_split :
    Lift1Prop.iff1 (arr (at0 0) content)
      (sep (arr (at0 0) (wb (at0 36))) (sep (arr (at0 4) (wb (bits.of_Z 32 nk))) (sep (arr (at0 8) (wb (at0 a_dm))) (sep (arr (at0 12) (wb (bits.of_Z 32 nd))) (sep (arr (at0 16) (wb (at0 a_nc))) (sep (arr (at0 20) (wb (bits.of_Z 32 nn))) (sep (arr (at0 24) (wb (at0 a_hs))) (sep (arr (at0 28) (wb (at0 a_ot))) (sep (arr (at0 32) (wb (bits.of_Z 32 no))) (sep (arr (at0 36) (kb)) (sep (arr (at0 a_dm) (dm)) (sep (arr (at0 a_nc) (nc)) (sep (arr (at0 a_hs) (hs)) (sep (arr (at0 a_ot) (ot)) (sep (arr (at0 a_buf) ((pre ++ old))) (sep (arr (at0 a_ob) (obuf)) (sep (arr (at0 a_out) (o0)) (sep (arr (at0 a_kp) ((of_pairs ks))) (arr (at0 a_ws) work))))))))))))))))))).
  Proof.
    pose proof len_pre_old as Lp. pose proof len_ks as Lks.
    unfold content.
    cut_at constr:(0) constr:(4) ltac:(rewrite wb_len; reflexivity).
    cut_at constr:(4) constr:(8) ltac:(rewrite wb_len; reflexivity).
    cut_at constr:(8) constr:(12) ltac:(rewrite wb_len; reflexivity).
    cut_at constr:(12) constr:(16) ltac:(rewrite wb_len; reflexivity).
    cut_at constr:(16) constr:(20) ltac:(rewrite wb_len; reflexivity).
    cut_at constr:(20) constr:(24) ltac:(rewrite wb_len; reflexivity).
    cut_at constr:(24) constr:(28) ltac:(rewrite wb_len; reflexivity).
    cut_at constr:(28) constr:(32) ltac:(rewrite wb_len; reflexivity).
    cut_at constr:(32) constr:(36) ltac:(rewrite wb_len; reflexivity).
    cut_at constr:(36) a_dm ltac:(reflexivity).
    cut_at a_dm a_nc ltac:(reflexivity).
    cut_at a_nc a_hs ltac:(reflexivity).
    cut_at a_hs a_ot ltac:(unfold a_ot; rewrite Hh; reflexivity).
    cut_at a_ot a_buf ltac:(reflexivity).
    cut_at a_buf a_ob ltac:(rewrite Lp; reflexivity).
    cut_at a_ob a_out ltac:(rewrite Hob; reflexivity).
    cut_at a_out a_kp ltac:(rewrite Ho0; reflexivity).
    cut_at a_kp a_ws ltac:(rewrite Lks; reflexivity).
    reflexivity.
  Qed.

  Lemma run_layout :
    (array scalar (bits.of_Z 32 4) (at0 0) desc * arr (at0 36) kb * arr (at0 a_dm) dm * arr (at0 a_nc) nc *
     arr (at0 a_hs) hs * arr (at0 a_ot) ot * arr (at0 a_buf) (pre ++ old) * arr (at0 a_ob) obuf *
     arr (at0 a_out) o0 * parr (at0 a_kp) ks * arr (at0 a_ws) work * emp True)%sep memr.
  Proof.
    assert (Hl : Z.of_nat (List.length content) <= 2 ^ 32).
    { unfold content. rewrite !(length_app (wb _)), !wb_len, (length_app kb), (length_app dm), (length_app nc),
        (length_app hs), (length_app ot), (length_app (pre ++ old)), (length_app obuf), (length_app o0),
        (length_app (of_pairs ks)), !Nat2Z.inj_add. rewrite len_pre_old, len_ks, Hob, Ho0, Hw, Hh.
      unfold nk, nd, nn, no in *. lia. }
    pose proof (arr_mem (at0 0) content Hl) as H0. unfold memr.
    pose proof (proj1 (content_split _) H0) as H. clear H0 Hl.
    seprewrite_in (bytes_parr ks (at0 a_kp)) H.
    repeat seprewrite_in wb_scalar H.
    unfold desc.
    seprewrite (desc_layout (at0 0) (at0 36) (bits.of_Z 32 nk) (at0 a_dm) (bits.of_Z 32 nd) (at0 a_nc)
                  (bits.of_Z 32 nn) (at0 a_hs) (at0 a_ot) (bits.of_Z 32 no)).
    change (Zmod.add (at0 0) (bits.of_Z 32 4)) with (at0 4).
    change (Zmod.add (at0 0) (bits.of_Z 32 8)) with (at0 8).
    change (Zmod.add (at0 0) (bits.of_Z 32 12)) with (at0 12).
    change (Zmod.add (at0 0) (bits.of_Z 32 16)) with (at0 16).
    change (Zmod.add (at0 0) (bits.of_Z 32 20)) with (at0 20).
    change (Zmod.add (at0 0) (bits.of_Z 32 24)) with (at0 24).
    change (Zmod.add (at0 0) (bits.of_Z 32 28)) with (at0 28).
    change (Zmod.add (at0 0) (bits.of_Z 32 32)) with (at0 32).
    ecancel_assumption.
  Qed.

  Hypothesis Hk : (List.length kb <= 128)%nat.

  (** [attest_report] termine sur [memr] et écrit le message et son tag. *)
  Theorem report_run :
    LeakageWeakestPrecondition.call FR "attest_report" [] [] memr
      [at0 0; at0 a_buf; at0 a_ob; at0 a_out; at0 a_kp; at0 a_ws]
      (fun _ t' m' _ => t' = [] /\ exists pre' tag R', (arr (at0 a_buf) (pre' ++ EN.message dm nc hs ot) *
         arr (at0 a_out) tag * R')%sep m' /\ List.length pre' = 128%nat /\ tag = EN.HMAC kb (EN.message dm nc hs ot)).
  Proof.
    assert (U : forall z, 0 <= z < 2 ^ 32 -> Zmod.unsigned (bits.of_Z 32 z) = z)
      by (intros; apply bits.unsigned_of_Z_small; assumption).
    eapply LeakageSemantics.weaken_call.
    - apply (report_closed (at0 0) (at0 a_buf) (at0 a_ob) (at0 a_out) (at0 a_kp) (at0 a_ws) (at0 36) (bits.of_Z 32 nk)
               (at0 a_dm) (bits.of_Z 32 nd) (at0 a_nc) (bits.of_Z 32 nn) (at0 a_hs) (at0 a_ot) (bits.of_Z 32 no)
               kb dm nc hs ot pre old obuf o0 work ks (emp True) [] [] memr).
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hk (conj Hh (conj _ (conj _ (conj _ (conj _ (conj _
        (conj _ (conj _ _)))))))))))))).
      + pose proof run_layout as H. unfold desc in H. ecancel_assumption.
      + apply U. unfold nk, nd, nn, no in *. lia.
      + apply U. unfold nk, nd, nn, no in *. lia.
      + apply U. unfold nk, nd, nn, no in *. lia.
      + apply U. unfold nk, nd, nn, no in *. lia.
      + exact Hpre.
      + exact Hol.
      + rewrite Hol. unfold nk, nd, nn, no in *. lia.
      + exact Hob.
      + exact Ho0.
      + exact Hw.
      + exact Hks.
      + exact HK.
    - cbv beta. intros k' t' m' rets (len & _ & HT & _ & pre' & obuf' & tag & work' & HM & Lpre & _ & _ & _ & _ & Htag).
      split; [exact HT|]. exists pre', tag. eexists. split; [ecancel_assumption|]. split; assumption.
  Qed.
End Run.

(** ---- témoin : les valeurs de [Instance.Exemple] ---- *)
Module E := Attest.Instance.Exemple.

(** Même valeur qu'[Instance.Exemple.tag_value], obtenue aussi avec le module [hmac] de Python. *)
Definition tagE : string :=
  "61f6db3667dae9ea654970d2fca4f333a2d0fa3802378177b78e2a45ad4c0606e98d23d3b41389927dcd3b1abbf516e0b2810f2206a6b86ae49c60a661c4b26e".

Lemma nolen_differs :
  EN.HMAC E.key (EN.message_nolen E.dom E.nonce (EN.SHA512 E.image) E.out) <> E.tg.
Proof. apply E.differ_by_hex. vm_compute. reflexivity. Qed.

(* Sans cette consigne, [Qed] évalue HMAC au lieu de déplier [E.tg]. *)
Strategy expand [E.tg tagE].

Theorem report_witness : exists m d buf ob out kp ws,
  LeakageWeakestPrecondition.call FR "attest_report" [] [] m [d; buf; ob; out; kp; ws]
    (fun _ t' m' _ => t' = [] /\ exists tag R', (arr out tag * R')%sep m' /\
       I.to_hex tag = tagE /\
       tag <> EN.HMAC E.key (EN.message_nolen E.dom E.nonce (EN.SHA512 E.image) E.out)).
Proof.
  do 7 eexists.
  eapply LeakageSemantics.weaken_call.
  - apply (report_run E.key E.dom E.nonce (EN.SHA512 E.image) E.out (repeat Byte.xaa 128) (repeat Byte.xaa (96 + List.length E.dom + List.length E.nonce + List.length E.out)) obuf0 out0 work0 ks0).
    + apply EN.SHA512_length.
    + vm_compute. reflexivity.
    + apply repeat_length.
    + apply repeat_length.
    + reflexivity.
    + reflexivity.
    + vm_compute. reflexivity.
    + reflexivity.
    + vm_compute. reflexivity.
    + apply Nat.leb_le. vm_compute. reflexivity.
  - cbv beta. intros k' t' m' rets (HT & pre' & tag & R' & HM & _ & Htag).
    split; [exact HT|]. exists tag. eexists. split; [ecancel_assumption|].
    change (tag = E.tg) in Htag. subst tag. split; [exact E.tag_value|].
    intros C. exact (nolen_differs (eq_sym C)).
Qed.

(** Bords : domaine, nonce et sortie vides ; la précondition est satisfiable et l'appel termine. *)
Theorem report_edges : exists m d buf ob out kp ws,
  LeakageWeakestPrecondition.call FR "attest_report" [] [] m [d; buf; ob; out; kp; ws]
    (fun _ t' m' _ => t' = [] /\ exists tag R', (arr out tag * R')%sep m' /\
       tag = EN.HMAC [] (EN.message [] [] (repeat Byte.x00 64) [])).
Proof.
  do 7 eexists.
  eapply LeakageSemantics.weaken_call.
  - apply (report_run [] [] [] (repeat Byte.x00 64) [] (repeat Byte.xaa 128) (repeat Byte.xaa (96 + List.length (@nil Init.Byte.byte) + List.length (@nil Init.Byte.byte) + List.length (@nil Init.Byte.byte))) obuf0 out0 work0 ks0).
    + reflexivity.
    + reflexivity.
    + apply repeat_length.
    + apply repeat_length.
    + reflexivity.
    + reflexivity.
    + vm_compute. reflexivity.
    + reflexivity.
    + vm_compute. reflexivity.
    + apply Nat.le_0_l.
  - cbv beta. intros k' t' m' rets (HT & pre' & tag & R' & HM & _ & Htag).
    split; [exact HT|]. exists tag. eexists. split; [ecancel_assumption|exact Htag].
Qed.

Print Assumptions report_closed.
Print Assumptions report_model.
Print Assumptions report_run.
Print Assumptions report_witness.
Print Assumptions report_edges.
