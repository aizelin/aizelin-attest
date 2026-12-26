(** [measured_ok] fermé sur la table concrète des fonctions, raccord au modèle, puis témoins : mémoire concrète
    pour une image quelconque (vide comprise), et deux images différentes qui donnent deux rapports différents. *)
From Stdlib Require Import ZArith List String Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Word.LittleEndianList coqutil.Byte coqutil.Map.Interface.
Require Import bedrock2.Syntax bedrock2.Semantics bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars.
Require Import bedrock2.LeakageSemantics bedrock2.LeakageWeakestPrecondition bedrock2.FE310CSemantics.
Require Import coqutil.Map.OfListWord coqutil.Map.SortedListWord coqutil.Map.SortedListString coqutil.Macros.WithBaseName.
From AizelinSB Require Import Sha512Code Sha512Mem Sha512Sched Sha512Main DiceMain.
From AizelinSB Require Sha512 Sha512Prims Sha512Block Sha512Steps Sha512Round Sha512Fold Sha512Compress Sha512Tail.
From Attest Require Sha512 Hex Hmac Protocole Encodage Instance.
From AizelinHmac Require Import HmacCode HmacMain HmacClosed ReportCode ReportMain ReportClosed MeasureCode MeasureMain.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Local Existing Instance coqutil.Map.SortedListString.map.
Local Existing Instance coqutil.Map.SortedListString.ok.
Local Existing Instance mem32.
Local Existing Instance mem32_ok.
Local Existing Instance pick0.
Local Notation arr := (array ptsto (bits.of_Z 32 1)).

Module P := Attest.Protocole.
Module I := Attest.Instance.
Module E := Attest.Instance.Exemple.

Definition fs_measure : list (string * Syntax.func) := fs_report ++ &[,attest_measured].
Definition FM := map.of_list fs_measure.

Ltac getm := unfold FM; vm_compute; reflexivity.

Lemma m_add64 : Sha512Prims.spec_of_add64 FM. Proof. refine (Sha512Prims.add64_ok FM _); getm. Qed.
Lemma m_bsig0 : Sha512Prims.spec_of_bsig0 FM. Proof. refine (Sha512Prims.bsig0_ok FM _); getm. Qed.
Lemma m_bsig1 : Sha512Prims.spec_of_bsig1 FM. Proof. refine (Sha512Prims.bsig1_ok FM _); getm. Qed.
Lemma m_ssig0 : Sha512Prims.spec_of_ssig0 FM. Proof. refine (Sha512Prims.ssig0_ok FM _); getm. Qed.
Lemma m_ssig1 : Sha512Prims.spec_of_ssig1 FM. Proof. refine (Sha512Prims.ssig1_ok FM _); getm. Qed.
Lemma m_be32 : Sha512Block.spec_of_be32 FM. Proof. refine (Sha512Block.be32_ok FM _); getm. Qed.
Lemma m_put_be32 : Sha512Tail.spec_of_put_be32 FM. Proof. refine (Sha512Tail.put_be32_ok FM _); getm. Qed.
Lemma m_pad_step : Sha512Tail.spec_of_pad_step FM. Proof. refine (Sha512Tail.pad_step_ok FM _); getm. Qed.
Lemma m_copy_step : Sha512Fold.spec_of_copy_step FM. Proof. refine (Sha512Fold.copy_step_ok FM _); getm. Qed.
Lemma m_copy_out : Sha512Tail.spec_of_copy_out FM.
Proof. refine (Sha512Tail.copy_out_ok FM _ m_put_be32 m_put_be32); getm. Qed.
Lemma m_blk_step : Sha512Steps.spec_of_blk_step FM. Proof. refine (Sha512Steps.blk_step_ok FM _ m_be32); getm. Qed.
Lemma m_sched_step : Sha512Sched.spec_of_sched_step FM.
Proof. refine (Sha512Sched.sched_step_ok FM _ m_ssig1 m_ssig0 m_add64 m_add64 m_add64); getm. Qed.
Lemma m_round_step : Sha512Round.spec_of_round_step FM.
Proof. refine (Sha512Round.round_step_ok FM _ m_bsig1 m_add64 m_add64 m_add64 m_add64 m_bsig0 m_add64 m_add64 m_add64); getm. Qed.
Lemma m_fold_step : Sha512Fold.spec_of_fold_step FM. Proof. refine (Sha512Fold.fold_step_ok FM _ m_add64); getm. Qed.
Lemma m_compress : Sha512Compress.spec_of_compress FM.
Proof. refine (Sha512Compress.compress_ok FM _ m_blk_step m_sched_step m_copy_step m_round_step m_fold_step); getm. Qed.
Lemma m_sha512_len : Sha512Main.spec_of_sha512_len FM.
Proof. refine (Sha512Main.sha512_len_ok FM _ m_compress m_pad_step m_put_be32 m_put_be32 m_compress m_copy_out); getm. Qed.
Lemma m_xpad_step : spec_of_xpad_step FM. Proof. refine (xpad_step_ok FM _); getm. Qed.
Lemma m_hmac : spec_of_hmac_sha512 FM.
Proof. refine (hmac_ok FM _ m_xpad_step m_sha512_len m_xpad_step m_sha512_len); getm. Qed.
Lemma m_put_len8 : spec_of_put_len8 FM. Proof. refine (put_len8_ok FM _ m_put_be32); getm. Qed.
Lemma m_copy_byte : spec_of_copy_byte FM. Proof. refine (copy_byte_ok FM _); getm. Qed.
Lemma m_copy_bytes : spec_of_copy_bytes FM. Proof. refine (copy_bytes_ok FM _ m_copy_byte); getm. Qed.
Lemma m_report_msg : spec_of_report_msg FM.
Proof.
  refine (report_msg_ok FM _ m_copy_bytes m_put_len8 m_put_len8 m_copy_bytes m_copy_bytes m_put_len8
            m_copy_bytes); getm.
Qed.

Lemma m_report : spec_of_attest_report FM. Proof. refine (report_ok FM _ m_report_msg m_hmac); getm. Qed.

(** Le contrat de [attest_measured] sur la table [fs_measure], sans hypothèse d'appelé. *)
Theorem measured_closed : spec_of_attest_measured FM.
Proof. refine (measured_ok FM _ m_sha512_len m_report); getm. Qed.

(** Raccord au modèle : le rapport signé porte [H image], l'empreinte du modèle appliquée à l'image présente en
    mémoire. [attendue] est l'image que le vérificateur attend, sans lien supposé avec [img]. *)
Theorem measured_model (d buf ob out kp ws key klen adom dlen an nlen ah ao olen aimg ilen : bits 32)
    (kb dm nc h0 ot img pre old obuf o0 work : list Init.Byte.byte) (ks : list (bits 32 * bits 32))
    (R : mem32 -> Prop) k t m (nl : nat) (Ex : P.bytes -> P.bytes -> Prop) (attendue : P.bytes) :
  (array scalar (bits.of_Z 32 4) d [key; klen; adom; dlen; an; nlen; ah; ao; olen; aimg; ilen] * arr key kb *
   arr adom dm * arr an nc * arr ah h0 * arr ao ot * arr aimg img * arr buf (pre ++ old) * arr ob obuf *
   arr out o0 * parr kp ks * arr ws work * R)%sep m ->
  Zmod.unsigned klen = Z.of_nat (List.length kb) -> Zmod.unsigned dlen = Z.of_nat (List.length dm) ->
  Zmod.unsigned nlen = Z.of_nat (List.length nc) -> Zmod.unsigned olen = Z.of_nat (List.length ot) ->
  Zmod.unsigned ilen = Z.of_nat (List.length img) ->
  (List.length kb <= 128)%nat -> List.length h0 = 64%nat -> List.length pre = 128%nat ->
  List.length old = (96 + List.length dm + List.length nc + List.length ot)%nat ->
  128 + Z.of_nat (List.length old) < 2 ^ 32 -> List.length obuf = 192%nat -> List.length o0 = 64%nat ->
  List.length work = 1024%nat -> List.length ks = 80%nat -> vals ks = AizelinSB.Sha512.K ->
  List.length nc = nl ->
  let S := I.attest kb dm nl Ex attendue in
  let r := P.Report nc (P.H S img) ot in
  LeakageWeakestPrecondition.call FM "attest_measured" k t m [d; buf; ob; out; kp; ws]
    (fun _ t' m' _ => t' = t /\ exists (pre' tag : P.bytes) R',
       (arr aimg img * arr ah (P.H S img) * arr buf (pre' ++ P.encode S r) * arr out tag * R')%sep m' /\
       List.length pre' = 128%nat /\ tag = P.mac S (P.encode S r)).
Proof.
  intros Hm H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 Hnl S r.
  eapply LeakageSemantics.weaken_call.
  - apply (measured_closed d buf ob out kp ws key klen adom dlen an nlen ah ao olen aimg ilen kb dm nc h0 ot img
             pre old obuf o0 work ks R k t m).
    repeat split; assumption.
  - cbv beta. intros k' t' m' rets (len & _ & HT & _ & pre' & obuf' & tag & work' & HM & Lpre & _ & _ & _ & _ & Htag).
    split; [exact HT|]. exists pre', tag.
    subst S r. rewrite I.encode_message by (cbn [P.rnonce P.rmeas P.H I.attest]; first [assumption | apply EN.SHA512_length]).
    cbn [P.rnonce P.rmeas P.rout P.H I.attest].
    eexists. split; [ecancel_assumption|]. split; [exact Lpre|exact Htag].
Qed.

Section Run.
  Variables (kb dm nc h0 ot img pre old obuf o0 work : list Init.Byte.byte) (ks : list (bits 32 * bits 32)).
  Let nk := Z.of_nat (List.length kb).
  Let nd := Z.of_nat (List.length dm).
  Let nn := Z.of_nat (List.length nc).
  Let no := Z.of_nat (List.length ot).
  Let ni := Z.of_nat (List.length img).
  Let a_dm := 44 + nk.
  Let a_nc := a_dm + nd.
  Let a_hs := a_nc + nn.
  Let a_ot := a_hs + 64.
  Let a_img := a_ot + no.
  Let a_buf := a_img + ni.
  Let a_ob := a_buf + (128 + (96 + nd + nn + no)).
  Let a_out := a_ob + 192.
  Let a_kp := a_out + 64.
  Let a_ws := a_kp + 640.

  Definition desc : list (bits 32) :=
    [at0 44; bits.of_Z 32 nk; at0 a_dm; bits.of_Z 32 nd; at0 a_nc; bits.of_Z 32 nn; at0 a_hs; at0 a_ot;
     bits.of_Z 32 no; at0 a_img; bits.of_Z 32 ni].

  Definition content : list Init.Byte.byte :=
    wb (at0 44) ++ (wb (bits.of_Z 32 nk) ++ (wb (at0 a_dm) ++ (wb (bits.of_Z 32 nd) ++ (wb (at0 a_nc) ++
    (wb (bits.of_Z 32 nn) ++ (wb (at0 a_hs) ++ (wb (at0 a_ot) ++ (wb (bits.of_Z 32 no) ++ (wb (at0 a_img) ++ (wb (bits.of_Z 32 ni) ++
    (kb ++ (dm ++ (nc ++ (h0 ++ (ot ++ (img ++ ((pre ++ old) ++ (obuf ++ (o0 ++ (of_pairs ks ++ work)))))))))))))))))))).

  Definition memr : mem32 := map.of_list_word_at (at0 0) content.

  Hypothesis Hh : List.length h0 = 64%nat.
  Hypothesis Hbig : nk + nd + nn + no + ni < 2 ^ 30.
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
      (sep (arr (at0 0) (wb (at0 44))) (sep (arr (at0 4) (wb (bits.of_Z 32 nk))) (sep (arr (at0 8) (wb (at0 a_dm))) (sep (arr (at0 12) (wb (bits.of_Z 32 nd))) (sep (arr (at0 16) (wb (at0 a_nc))) (sep (arr (at0 20) (wb (bits.of_Z 32 nn))) (sep (arr (at0 24) (wb (at0 a_hs))) (sep (arr (at0 28) (wb (at0 a_ot))) (sep (arr (at0 32) (wb (bits.of_Z 32 no))) (sep (arr (at0 36) (wb (at0 a_img))) (sep (arr (at0 40) (wb (bits.of_Z 32 ni))) (sep (arr (at0 44) (kb)) (sep (arr (at0 a_dm) (dm)) (sep (arr (at0 a_nc) (nc)) (sep (arr (at0 a_hs) (h0)) (sep (arr (at0 a_ot) (ot)) (sep (arr (at0 a_img) (img)) (sep (arr (at0 a_buf) ((pre ++ old))) (sep (arr (at0 a_ob) (obuf)) (sep (arr (at0 a_out) (o0)) (sep (arr (at0 a_kp) ((of_pairs ks))) (arr (at0 a_ws) work)))))))))))))))))))))).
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
    cut_at constr:(36) constr:(40) ltac:(rewrite wb_len; reflexivity).
    cut_at constr:(40) constr:(44) ltac:(rewrite wb_len; reflexivity).
    cut_at constr:(44) a_dm ltac:(reflexivity).
    cut_at a_dm a_nc ltac:(reflexivity).
    cut_at a_nc a_hs ltac:(reflexivity).
    cut_at a_hs a_ot ltac:(unfold a_ot; rewrite Hh; reflexivity).
    cut_at a_ot a_img ltac:(reflexivity).
    cut_at a_img a_buf ltac:(reflexivity).
    cut_at a_buf a_ob ltac:(rewrite Lp; reflexivity).
    cut_at a_ob a_out ltac:(rewrite Hob; reflexivity).
    cut_at a_out a_kp ltac:(rewrite Ho0; reflexivity).
    cut_at a_kp a_ws ltac:(rewrite Lks; reflexivity).
    reflexivity.
  Qed.

  Lemma run_layout :
    (array scalar (bits.of_Z 32 4) (at0 0) desc * arr (at0 44) kb * arr (at0 a_dm) dm * arr (at0 a_nc) nc *
     arr (at0 a_hs) h0 * arr (at0 a_ot) ot * arr (at0 a_img) img *
     arr (at0 a_buf) (pre ++ old) * arr (at0 a_ob) obuf *
     arr (at0 a_out) o0 * parr (at0 a_kp) ks * arr (at0 a_ws) work * emp True)%sep memr.
  Proof.
    assert (Hl : Z.of_nat (List.length content) <= 2 ^ 32).
    { unfold content. rewrite !(length_app (wb _)), !wb_len, (length_app kb), (length_app dm), (length_app nc),
        (length_app h0), (length_app ot), (length_app img), (length_app (pre ++ old)), (length_app obuf), (length_app o0),
        (length_app (of_pairs ks)), !Nat2Z.inj_add. rewrite len_pre_old, len_ks, Hob, Ho0, Hw, Hh.
      unfold nk, nd, nn, no, ni in *. lia. }
    pose proof (arr_mem (at0 0) content Hl) as H0. unfold memr.
    pose proof (proj1 (content_split _) H0) as H. clear H0 Hl.
    seprewrite_in (bytes_parr ks (at0 a_kp)) H.
    repeat seprewrite_in wb_scalar H.
    unfold desc.
    seprewrite (desc_image (at0 0) (at0 44) (bits.of_Z 32 nk) (at0 a_dm) (bits.of_Z 32 nd) (at0 a_nc)
                  (bits.of_Z 32 nn) (at0 a_hs) (at0 a_ot) (bits.of_Z 32 no) (at0 a_img) (bits.of_Z 32 ni)).
    seprewrite (desc_layout (at0 0) (at0 44) (bits.of_Z 32 nk) (at0 a_dm) (bits.of_Z 32 nd) (at0 a_nc)
                  (bits.of_Z 32 nn) (at0 a_hs) (at0 a_ot) (bits.of_Z 32 no)).
    change (Zmod.add (at0 0) (bits.of_Z 32 4)) with (at0 4).
    change (Zmod.add (at0 0) (bits.of_Z 32 8)) with (at0 8).
    change (Zmod.add (at0 0) (bits.of_Z 32 12)) with (at0 12).
    change (Zmod.add (at0 0) (bits.of_Z 32 16)) with (at0 16).
    change (Zmod.add (at0 0) (bits.of_Z 32 20)) with (at0 20).
    change (Zmod.add (at0 0) (bits.of_Z 32 24)) with (at0 24).
    change (Zmod.add (at0 0) (bits.of_Z 32 28)) with (at0 28).
    change (Zmod.add (at0 0) (bits.of_Z 32 32)) with (at0 32).
    change (Zmod.add (at0 0) (bits.of_Z 32 36)) with (at0 36).
    change (Zmod.add (at0 0) (bits.of_Z 32 40)) with (at0 40).
    ecancel_assumption.
  Qed.

  Hypothesis Hk : (List.length kb <= 128)%nat.

  (** [attest_measured] termine sur [memr], l'image est intacte, la zone [h] reçoit son SHA-512 et le tag porte dessus. *)
  Theorem measured_run :
    LeakageWeakestPrecondition.call FM "attest_measured" [] [] memr
      [at0 0; at0 a_buf; at0 a_ob; at0 a_out; at0 a_kp; at0 a_ws]
      (fun _ t' m' _ => t' = [] /\ exists pre' tag R', (arr (at0 a_img) img * arr (at0 a_hs) (EN.SHA512 img) *
         arr (at0 a_buf) (pre' ++ EN.message dm nc (EN.SHA512 img) ot) * arr (at0 a_out) tag * R')%sep m' /\
       List.length pre' = 128%nat /\ tag = EN.HMAC kb (EN.message dm nc (EN.SHA512 img) ot)).
  Proof.
    assert (U : forall z, 0 <= z < 2 ^ 32 -> Zmod.unsigned (bits.of_Z 32 z) = z)
      by (intros; apply bits.unsigned_of_Z_small; assumption).
    eapply LeakageSemantics.weaken_call.
    - apply (measured_closed (at0 0) (at0 a_buf) (at0 a_ob) (at0 a_out) (at0 a_kp) (at0 a_ws) (at0 44) (bits.of_Z 32 nk)
               (at0 a_dm) (bits.of_Z 32 nd) (at0 a_nc) (bits.of_Z 32 nn) (at0 a_hs) (at0 a_ot) (bits.of_Z 32 no)
               (at0 a_img) (bits.of_Z 32 ni) kb dm nc h0 ot img pre old obuf o0 work ks (emp True) [] [] memr).
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hk (conj Hh (conj _ (conj _ (conj _ (conj _ (conj _
        (conj _ (conj _ _))))))))))))))).
      + pose proof run_layout as H. unfold desc in H. ecancel_assumption.
      + apply U. unfold nk, nd, nn, no, ni in *. lia.
      + apply U. unfold nk, nd, nn, no, ni in *. lia.
      + apply U. unfold nk, nd, nn, no, ni in *. lia.
      + apply U. unfold nk, nd, nn, no, ni in *. lia.
      + apply U. unfold nk, nd, nn, no, ni in *. lia.
      + exact Hpre.
      + exact Hol.
      + rewrite Hol. unfold nk, nd, nn, no, ni in *. lia.
      + exact Hob.
      + exact Ho0.
      + exact Hw.
      + exact Hks.
      + exact HK.
    - cbv beta. intros k' t' m' rets (len & _ & HT & _ & pre' & obuf' & tag & work' & HM & Lpre & _ & _ & _ & _ & Htag).
      split; [exact HT|]. exists pre', tag. eexists. split; [ecancel_assumption|]. split; assumption.
  Qed.
End Run.

(** ---- témoins ---- *)
(** Image d'un octet différent de [E.image] (« programme »). *)
Definition image2 : list Init.Byte.byte := I.of_ascii "programmf".
Definition tg2 : list Init.Byte.byte := EN.HMAC E.key (EN.message E.dom E.nonce (EN.SHA512 image2) E.out).

Lemma h_differs : EN.SHA512 image2 <> EN.SHA512 E.image.
Proof. apply E.differ_by_hex. vm_compute. reflexivity. Qed.
Lemma tag_differs : tg2 <> E.tg.
Proof. apply E.differ_by_hex. vm_compute. reflexivity. Qed.

(* Sans cette consigne, [Qed] évalue HMAC et SHA-512 au lieu de déplier les noms. *)
Strategy expand [E.tg tg2 tagE].

(** Appel concret sur une image quelconque, avec les valeurs de l'exemple du modèle. *)
Lemma measured_exemple (img : list Init.Byte.byte) : Z.of_nat (List.length img) < 2 ^ 20 ->
  exists m d buf ob out kp ws aimg ah,
  (exists R, (arr aimg img * arr ah (repeat Byte.xaa 64) * R)%sep m) /\
  LeakageWeakestPrecondition.call FM "attest_measured" [] [] m [d; buf; ob; out; kp; ws]
    (fun _ t' m' _ => t' = [] /\ exists tag R', (arr aimg img * arr ah (EN.SHA512 img) * arr out tag * R')%sep m' /\
       tag = EN.HMAC E.key (EN.message E.dom E.nonce (EN.SHA512 img) E.out)).
Proof.
  intros Hi. do 9 eexists.
  assert (Lk : (List.length E.key <= 128)%nat) by (apply Nat.leb_le; vm_compute; reflexivity).
  assert (Big : Z.of_nat (List.length E.key) + Z.of_nat (List.length E.dom) + Z.of_nat (List.length E.nonce) +
    Z.of_nat (List.length E.out) + Z.of_nat (List.length img) < 2 ^ 30).
  { replace (List.length E.key) with 32%nat by (vm_compute; reflexivity).
    replace (List.length E.dom) with 17%nat by (vm_compute; reflexivity).
    replace (List.length E.nonce) with 16%nat by (vm_compute; reflexivity).
    replace (List.length E.out) with 2%nat by (vm_compute; reflexivity). lia. }
  split.
  - eexists. pose proof (run_layout E.key E.dom E.nonce (repeat Byte.xaa 64) E.out img (repeat Byte.xaa 128)
      (repeat Byte.xaa (96 + List.length E.dom + List.length E.nonce + List.length E.out)) obuf0 out0 work0 ks0
      (repeat_length _ _) Big (repeat_length _ _) (repeat_length _ _) eq_refl eq_refl ltac:(vm_compute; reflexivity)
      ltac:(vm_compute; reflexivity)) as H.
    ecancel_assumption.
  - eapply LeakageSemantics.weaken_call.
    + apply (measured_run E.key E.dom E.nonce (repeat Byte.xaa 64) E.out img (repeat Byte.xaa 128)
        (repeat Byte.xaa (96 + List.length E.dom + List.length E.nonce + List.length E.out)) obuf0 out0 work0 ks0
        (repeat_length _ _) Big (repeat_length _ _) (repeat_length _ _) eq_refl eq_refl ltac:(vm_compute; reflexivity)
        eq_refl ltac:(vm_compute; reflexivity) Lk).
    + cbv beta. intros k' t' m' rets (HT & pre' & tag & R' & HM & _ & Htag).
      split; [exact HT|]. exists tag. eexists. split; [ecancel_assumption|exact Htag].
Qed.

(** Témoin et cas fautif. Deux appels identiques sauf l'image : chacun écrit en [h] le SHA-512 de son image
    (initialement 0xaa), les empreintes et les tags diffèrent, et le premier tag est celui de l'exemple du modèle. *)
Theorem measured_witness :
  (exists m d buf ob out kp ws aimg ah,
    (exists R, (arr aimg E.image * arr ah (repeat Byte.xaa 64) * R)%sep m) /\
    LeakageWeakestPrecondition.call FM "attest_measured" [] [] m [d; buf; ob; out; kp; ws]
      (fun _ t' m' _ => t' = [] /\ exists tag R',
        (arr aimg E.image * arr ah (EN.SHA512 E.image) * arr out tag * R')%sep m' /\ I.to_hex tag = tagE)) /\
  (exists m d buf ob out kp ws aimg ah,
    (exists R, (arr aimg image2 * arr ah (repeat Byte.xaa 64) * R)%sep m) /\
    LeakageWeakestPrecondition.call FM "attest_measured" [] [] m [d; buf; ob; out; kp; ws]
      (fun _ t' m' _ => t' = [] /\ exists tag R',
        (arr aimg image2 * arr ah (EN.SHA512 image2) * arr out tag * R')%sep m' /\ tag <> E.tg)) /\
  EN.SHA512 image2 <> EN.SHA512 E.image.
Proof.
  split; [|split; [|exact h_differs]].
  - destruct (measured_exemple E.image ltac:(vm_compute; reflexivity)) as (m & d & buf & ob & out & kp & ws & aimg & ah & Hm & Hc).
    exists m, d, buf, ob, out, kp, ws, aimg, ah. split; [exact Hm|].
    eapply LeakageSemantics.weaken_call; [exact Hc|].
    cbv beta. intros k' t' m' rets (HT & tag & R' & HM & Htag).
    split; [exact HT|]. exists tag, R'. split; [exact HM|].
    change (tag = E.tg) in Htag. subst tag. exact E.tag_value.
  - destruct (measured_exemple image2 ltac:(vm_compute; reflexivity)) as (m & d & buf & ob & out & kp & ws & aimg & ah & Hm & Hc).
    exists m, d, buf, ob, out, kp, ws, aimg, ah. split; [exact Hm|].
    eapply LeakageSemantics.weaken_call; [exact Hc|].
    cbv beta. intros k' t' m' rets (HT & tag & R' & HM & Htag).
    split; [exact HT|]. exists tag, R'. split; [exact HM|].
    change (tag = tg2) in Htag. subst tag. exact tag_differs.
Qed.

(** Bord : image vide, la précondition est satisfiable et l'appel termine. *)
Theorem measured_edges : exists m d buf ob out kp ws aimg ah,
  (exists R, (arr aimg [] * arr ah (repeat Byte.xaa 64) * R)%sep m) /\
  LeakageWeakestPrecondition.call FM "attest_measured" [] [] m [d; buf; ob; out; kp; ws]
    (fun _ t' m' _ => t' = [] /\ exists tag R', (arr aimg [] * arr ah (EN.SHA512 []) * arr out tag * R')%sep m' /\
       tag = EN.HMAC E.key (EN.message E.dom E.nonce (EN.SHA512 []) E.out)).
Proof. apply measured_exemple. reflexivity. Qed.

Print Assumptions measured_closed.
Print Assumptions measured_model.
Print Assumptions measured_run.
Print Assumptions measured_witness.
Print Assumptions measured_edges.
