(** [attest_measured_wiped_ok] fermé sur la table concrète des fonctions, puis témoins : mémoire concrète aux zones
    de travail non nulles, et deux images différentes qui donnent deux rapports différents. *)
From Stdlib Require Import ZArith List String Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Word.LittleEndianList coqutil.Byte coqutil.Map.Interface.
Require Import bedrock2.Syntax bedrock2.Semantics bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars.
Require Import bedrock2.LeakageSemantics bedrock2.LeakageWeakestPrecondition bedrock2.FE310CSemantics.
Require Import coqutil.Map.OfListWord coqutil.Map.SortedListWord coqutil.Map.SortedListString coqutil.Macros.WithBaseName.
From AizelinSB Require Import Sha512Code Sha512Mem Sha512Sched Sha512Main DiceMain.
From AizelinSB Require Sha512 Sha512Prims Sha512Block Sha512Steps Sha512Round Sha512Fold Sha512Compress Sha512Tail.
From Attest Require Sha512 Hex Hmac Protocole Encodage Instance.
From AizelinHmac Require Import HmacCode HmacMain HmacClosed ReportCode ReportMain ReportClosed MeasureCode MeasureMain MeasureClosed WipeCode WipeMain FullCode FullMain.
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

Definition fs_full : list (string * Syntax.func) := fs_measure ++ &[,wipe_byte; wipe; attest_measured_wiped].
Definition FF := map.of_list fs_full.

Ltac getf := unfold FF; vm_compute; reflexivity.

Section Closed.
  Context {pick_sp: PickSp}.

Lemma f_add64 : Sha512Prims.spec_of_add64 FF. Proof. refine (Sha512Prims.add64_ok FF _); getf. Qed.
Lemma f_bsig0 : Sha512Prims.spec_of_bsig0 FF. Proof. refine (Sha512Prims.bsig0_ok FF _); getf. Qed.
Lemma f_bsig1 : Sha512Prims.spec_of_bsig1 FF. Proof. refine (Sha512Prims.bsig1_ok FF _); getf. Qed.
Lemma f_ssig0 : Sha512Prims.spec_of_ssig0 FF. Proof. refine (Sha512Prims.ssig0_ok FF _); getf. Qed.
Lemma f_ssig1 : Sha512Prims.spec_of_ssig1 FF. Proof. refine (Sha512Prims.ssig1_ok FF _); getf. Qed.
Lemma f_be32 : Sha512Block.spec_of_be32 FF. Proof. refine (Sha512Block.be32_ok FF _); getf. Qed.
Lemma f_put_be32 : Sha512Tail.spec_of_put_be32 FF. Proof. refine (Sha512Tail.put_be32_ok FF _); getf. Qed.
Lemma f_pad_step : Sha512Tail.spec_of_pad_step FF. Proof. refine (Sha512Tail.pad_step_ok FF _); getf. Qed.
Lemma f_copy_step : Sha512Fold.spec_of_copy_step FF. Proof. refine (Sha512Fold.copy_step_ok FF _); getf. Qed.
Lemma f_copy_out : Sha512Tail.spec_of_copy_out FF.
Proof. refine (Sha512Tail.copy_out_ok FF _ f_put_be32 f_put_be32); getf. Qed.
Lemma f_blk_step : Sha512Steps.spec_of_blk_step FF. Proof. refine (Sha512Steps.blk_step_ok FF _ f_be32); getf. Qed.
Lemma f_sched_step : Sha512Sched.spec_of_sched_step FF.
Proof. refine (Sha512Sched.sched_step_ok FF _ f_ssig1 f_ssig0 f_add64 f_add64 f_add64); getf. Qed.
Lemma f_round_step : Sha512Round.spec_of_round_step FF.
Proof. refine (Sha512Round.round_step_ok FF _ f_bsig1 f_add64 f_add64 f_add64 f_add64 f_bsig0 f_add64 f_add64 f_add64); getf. Qed.
Lemma f_fold_step : Sha512Fold.spec_of_fold_step FF. Proof. refine (Sha512Fold.fold_step_ok FF _ f_add64); getf. Qed.
Lemma f_compress : Sha512Compress.spec_of_compress FF.
Proof. refine (Sha512Compress.compress_ok FF _ f_blk_step f_sched_step f_copy_step f_round_step f_fold_step); getf. Qed.
Lemma f_sha512_len : Sha512Main.spec_of_sha512_len FF.
Proof. refine (Sha512Main.sha512_len_ok FF _ f_compress f_pad_step f_put_be32 f_put_be32 f_compress f_copy_out); getf. Qed.
Lemma f_xpad_step : spec_of_xpad_step FF. Proof. refine (xpad_step_ok FF _); getf. Qed.
Lemma f_hmac : spec_of_hmac_sha512 FF.
Proof. refine (hmac_ok FF _ f_xpad_step f_sha512_len f_xpad_step f_sha512_len); getf. Qed.
Lemma f_put_len8 : spec_of_put_len8 FF. Proof. refine (put_len8_ok FF _ f_put_be32); getf. Qed.
Lemma f_copy_byte : spec_of_copy_byte FF. Proof. refine (copy_byte_ok FF _); getf. Qed.
Lemma f_copy_bytes : spec_of_copy_bytes FF. Proof. refine (copy_bytes_ok FF _ f_copy_byte); getf. Qed.
Lemma f_report_msg : spec_of_report_msg FF.
Proof.
  refine (report_msg_ok FF _ f_copy_bytes f_put_len8 f_put_len8 f_copy_bytes f_copy_bytes f_put_len8
            f_copy_bytes); getf.
Qed.

Lemma f_report : spec_of_attest_report FF. Proof. refine (report_ok FF _ f_report_msg f_hmac); getf. Qed.
Lemma f_measured : spec_of_attest_measured FF. Proof. refine (measured_ok FF _ f_sha512_len f_report); getf. Qed.
Lemma f_wipe_byte : spec_of_wipe_byte FF. Proof. refine (wipe_byte_ok FF _); getf. Qed.
Lemma f_wipe : spec_of_wipe FF. Proof. refine (wipe_ok FF _ f_wipe_byte); getf. Qed.

(** Le contrat d'[attest_measured_wiped] sur la table [fs_full], sans hypothèse d'appelé. *)
Theorem attest_measured_wiped_closed : spec_of_attest_measured_wiped FF.
Proof. refine (attest_measured_wiped_ok FF _ f_measured f_wipe f_wipe f_wipe); getf. Qed.
End Closed.

Local Existing Instance pick0.

(** ---- témoins : mémoire de [MeasureClosed.run_layout], zones de travail et zone [h] remplies de 0xaa ---- *)

(** Appel concret sur une image quelconque de moins de 1 Mio, avec les valeurs de l'exemple du modèle. *)
Lemma full_exemple (img : list Init.Byte.byte) : Z.of_nat (List.length img) < 2 ^ 20 ->
  exists m d buf ob out kp ws key aimg ah (pre old obuf work : list Init.Byte.byte),
  (exists R, (arr key E.key * arr aimg img * arr ah (repeat Byte.xaa 64) * arr buf (pre ++ old) * arr ob obuf *
              arr ws work * R)%sep m) /\
  pre ++ old <> zeros (List.length (pre ++ old)) /\ obuf <> zeros 192 /\ work <> zeros 1024 /\
  LeakageWeakestPrecondition.call FF "attest_measured_wiped" [] [] m [d; buf; ob; out; kp; ws]
    (fun _ t' m' _ => t' = [] /\ exists R',
       (arr key E.key * arr aimg img * arr ah (EN.SHA512 img) *
        arr buf (zeros (List.length (pre ++ old))) * arr ob (zeros 192) * arr ws (zeros 1024) *
        arr out (EN.HMAC E.key (EN.message E.dom E.nonce (EN.SHA512 img) E.out)) * R')%sep m').
Proof.
  intros Hi.
  set (h0 := repeat Byte.xaa 64).
  set (pre := repeat Byte.xaa 128).
  set (old := repeat Byte.xaa (96 + List.length E.dom + List.length E.nonce + List.length E.out)).
  assert (Hh : List.length h0 = 64%nat) by apply repeat_length.
  assert (Hpre : List.length pre = 128%nat) by apply repeat_length.
  assert (Hol : List.length old = (96 + List.length E.dom + List.length E.nonce + List.length E.out)%nat)
    by apply repeat_length.
  assert (Big : Z.of_nat (List.length E.key) + Z.of_nat (List.length E.dom) + Z.of_nat (List.length E.nonce) +
    Z.of_nat (List.length E.out) + Z.of_nat (List.length img) < 2 ^ 30).
  { replace (List.length E.key) with 32%nat by (vm_compute; reflexivity).
    replace (List.length E.dom) with 17%nat by (vm_compute; reflexivity).
    replace (List.length E.nonce) with 16%nat by (vm_compute; reflexivity).
    replace (List.length E.out) with 2%nat by (vm_compute; reflexivity). lia. }
  assert (Hks : List.length ks0 = 80%nat) by (vm_compute; reflexivity).
  assert (HK : vals ks0 = AizelinSB.Sha512.K) by (vm_compute; reflexivity).
  assert (Hk : (List.length E.key <= 128)%nat) by (apply Nat.leb_le; vm_compute; reflexivity).
  assert (Hob : List.length obuf0 = 192%nat) by reflexivity.
  assert (Ho0 : List.length out0 = 64%nat) by reflexivity.
  assert (Hw : List.length work0 = 1024%nat) by reflexivity.
  pose proof (run_layout E.key E.dom E.nonce h0 E.out img pre old obuf0 out0 work0 ks0 Hh Big Hpre Hol Hob Ho0 Hw Hks)
    as L.
  set (nk := Z.of_nat (List.length E.key)) in *. set (nd := Z.of_nat (List.length E.dom)) in *.
  set (nn := Z.of_nat (List.length E.nonce)) in *. set (no := Z.of_nat (List.length E.out)) in *.
  set (ni := Z.of_nat (List.length img)) in *.
  set (a_img := 44 + nk + nd + nn + 64 + no).
  set (a_buf := a_img + ni).
  set (a_ob := a_buf + (128 + (96 + nd + nn + no))).
  exists (memr E.key E.dom E.nonce h0 E.out img pre old obuf0 out0 work0 ks0), (at0 0), (at0 a_buf), (at0 a_ob),
    (at0 (a_ob + 192)), (at0 (a_ob + 192 + 64)), (at0 (a_ob + 192 + 64 + 640)), (at0 44), (at0 a_img),
    (at0 (44 + nk + nd + nn)).
  exists pre, old, obuf0, work0.
  split; [eexists; subst a_ob a_buf a_img nk nd nn no ni; ecancel_assumption|].
  split; [discriminate|]. split; [discriminate|]. split; [discriminate|].
  assert (U : forall z, 0 <= z < 2 ^ 32 -> Zmod.unsigned (bits.of_Z 32 z) = z)
    by (intros; apply bits.unsigned_of_Z_small; assumption).
  eapply LeakageSemantics.weaken_call.
  - apply (attest_measured_wiped_closed (at0 0) (at0 a_buf) (at0 a_ob) (at0 (a_ob + 192)) (at0 (a_ob + 192 + 64))
             (at0 (a_ob + 192 + 64 + 640)) (at0 44) (bits.of_Z 32 nk) (at0 (44 + nk)) (bits.of_Z 32 nd)
             (at0 (44 + nk + nd)) (bits.of_Z 32 nn) (at0 (44 + nk + nd + nn)) (at0 (44 + nk + nd + nn + 64))
             (bits.of_Z 32 no) (at0 a_img) (bits.of_Z 32 ni)
             E.key E.dom E.nonce h0 E.out img pre old obuf0 out0 work0 ks0 (emp True) [] []
             (memr E.key E.dom E.nonce h0 E.out img pre old obuf0 out0 work0 ks0)).
    unfold desc in L. subst a_ob a_buf a_img nk nd nn no ni.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hk (conj Hh (conj Hpre (conj Hol (conj _ (conj Hob
      (conj Ho0 (conj Hw (conj Hks HK))))))))))))))).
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

(** Témoin et cas fautif : le premier appel écrit le tag de l'exemple du modèle, le second (image différant d'un
    octet) une autre empreinte et un autre tag ; dans les deux, image et clé intactes et zones de travail nulles. *)
Theorem full_witness :
  (exists m d buf ob out kp ws key aimg ah (pre old obuf work : list Init.Byte.byte),
    (exists R, (arr key E.key * arr aimg E.image * arr ah (repeat Byte.xaa 64) * arr buf (pre ++ old) * arr ob obuf *
                arr ws work * R)%sep m) /\
    pre ++ old <> zeros (List.length (pre ++ old)) /\ obuf <> zeros 192 /\ work <> zeros 1024 /\
    LeakageWeakestPrecondition.call FF "attest_measured_wiped" [] [] m [d; buf; ob; out; kp; ws]
      (fun _ t' m' _ => t' = [] /\ exists tag R',
         (arr key E.key * arr aimg E.image * arr ah (EN.SHA512 E.image) *
          arr buf (zeros (List.length (pre ++ old))) * arr ob (zeros 192) * arr ws (zeros 1024) *
          arr out tag * R')%sep m' /\ I.to_hex tag = tagE)) /\
  (exists m d buf ob out kp ws key aimg ah (pre old obuf work : list Init.Byte.byte),
    (exists R, (arr key E.key * arr aimg image2 * arr ah (repeat Byte.xaa 64) * arr buf (pre ++ old) * arr ob obuf *
                arr ws work * R)%sep m) /\
    pre ++ old <> zeros (List.length (pre ++ old)) /\ obuf <> zeros 192 /\ work <> zeros 1024 /\
    LeakageWeakestPrecondition.call FF "attest_measured_wiped" [] [] m [d; buf; ob; out; kp; ws]
      (fun _ t' m' _ => t' = [] /\ exists tag R',
         (arr key E.key * arr aimg image2 * arr ah (EN.SHA512 image2) *
          arr buf (zeros (List.length (pre ++ old))) * arr ob (zeros 192) * arr ws (zeros 1024) *
          arr out tag * R')%sep m' /\ tag <> E.tg)) /\
  EN.SHA512 image2 <> EN.SHA512 E.image.
Proof.
  split; [|split; [|exact h_differs]].
  - destruct (full_exemple E.image ltac:(vm_compute; reflexivity))
      as (m & d & buf & ob & out & kp & ws & key & aimg & ah & pre & old & obuf & work & Hm & N1 & N2 & N3 & Hc).
    exists m, d, buf, ob, out, kp, ws, key, aimg, ah, pre, old, obuf, work.
    split; [exact Hm|]. split; [exact N1|]. split; [exact N2|]. split; [exact N3|].
    eapply LeakageSemantics.weaken_call; [exact Hc|].
    cbv beta. intros k' t' m' rets (HT & R' & HM).
    split; [exact HT|]. eexists. exists R'. split; [exact HM|].
    change (I.to_hex E.tg = tagE). exact E.tag_value.
  - destruct (full_exemple image2 ltac:(vm_compute; reflexivity))
      as (m & d & buf & ob & out & kp & ws & key & aimg & ah & pre & old & obuf & work & Hm & N1 & N2 & N3 & Hc).
    exists m, d, buf, ob, out, kp, ws, key, aimg, ah, pre, old, obuf, work.
    split; [exact Hm|]. split; [exact N1|]. split; [exact N2|]. split; [exact N3|].
    eapply LeakageSemantics.weaken_call; [exact Hc|].
    cbv beta. intros k' t' m' rets (HT & R' & HM).
    split; [exact HT|]. eexists. exists R'. split; [exact HM|].
    change (tg2 <> E.tg). exact tag_differs.
Qed.

Print Assumptions attest_measured_wiped_closed.
Print Assumptions full_witness.
