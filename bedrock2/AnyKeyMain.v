(** Correction d'[attest_any_key] (AnyKeyCode.v) : contrat d'[attest_measured_wiped] sans borne sur la longueur de la
    clé. Le tag est le HMAC de la clé donnée, le descripteur et la clé sont inchangés, [hk] ne contient que des zéros
    au retour. La seule borne sur la clé est celle de sa longueur sur un mot (contrat de [sha512]). *)
Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require bedrock2.LeakageWeakestPreconditionProperties.
From coqutil.Tactics Require Import Tactics letexists eabstract.
Require Import bedrock2.LeakageProgramLogic bedrock2.Scalars bedrock2.Array bedrock2.ZnWords.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties coqutil.Byte coqutil.Map.Properties.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia String.
Import ListNotations.
From AizelinSB Require Import Sha512 Sha512Bits Sha512Code Sha512Mem Sha512Prims Sha512Sched Sha512Compress Sha512Loop Sha512Tail Sha512Main DiceMain.
From Attest Require Sha512 Hmac Protocole Encodage.
From AizelinHmac Require Import HmacCode HmacMain ReportCode ReportMain MeasureCode MeasureMain WipeCode WipeMain FullCode FullMain AnyKeyCode.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

(** Une clé plus longue qu'un bloc et son empreinte donnent le même HMAC. *)
Lemma hmac_long_key k m : (128 < List.length k)%nat ->
  Attest.Hmac.hmac_sha512 k m = Attest.Hmac.hmac_sha512 (Attest.Sha512.sha512 k) m.
Proof.
  intros Hk.
  assert (E : Attest.Hmac.key_block (Attest.Sha512.sha512 k) = Attest.Hmac.key_block k).
  { unfold Attest.Hmac.key_block.
    assert (B : Attest.Hmac.block = 128%nat) by reflexivity.
    rewrite Attest.Hmac.sha512_length, B.
    destruct (Nat.ltb_spec 128 64); [lia|].
    destruct (Nat.ltb_spec 128 (List.length k)); [|lia].
    rewrite Attest.Hmac.sha512_length. reflexivity. }
  unfold Attest.Hmac.hmac_sha512. rewrite E. reflexivity.
Qed.

Lemma HMAC_long_key k m : (128 < List.length k)%nat -> EN.HMAC k m = EN.HMAC (EN.SHA512 k) m.
Proof.
  intros Hk. unfold EN.HMAC. rewrite EN.SHA512_spec. f_equal.
  apply hmac_long_key. rewrite length_map. exact Hk.
Qed.

(** La trace de fuite garde celle de l'appelant en suffixe. *)
Lemma suffix_cons {A} (k l : list A) a : (exists p, l = p ++ k) -> exists p, a :: l = p ++ k.
Proof. intros (p & ->). exists (a :: p). reflexivity. Qed.
Lemma suffix_app {A} (k l q : list A) : (exists p, l = p ++ k) -> exists p, q ++ l = p ++ k.
Proof. intros (p & ->). exists (q ++ p). apply app_assoc. Qed.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.
  Local Notation arr := (array ptsto (bits.of_Z 32 1)).
  Local Existing Instance Sha512Main.spec_of_sha512_len.
  Local Existing Instance spec_of_attest_measured_wiped.
  Local Existing Instance spec_of_wipe.

  Global Instance spec_of_attest_any_key : spec_of "attest_any_key" :=
    fnspec! "attest_any_key" d buf ob out kp ws hk /
        (key klen adom dlen an nlen ah ao olen aimg ilen : word)
        (kb dm nc h0 ot img pre old obuf o0 work hk0 : list Init.Byte.byte) (ks : list (word * word)) R ~> len,
    { requires k tr m := m =* array scalar (bits.of_Z 32 4) d [key; klen; adom; dlen; an; nlen; ah; ao; olen; aimg; ilen] *
          arr key kb * arr adom dm * arr an nc * arr ah h0 * arr ao ot * arr aimg img * arr buf (pre ++ old) *
          arr ob obuf * arr out o0 * parr kp ks * arr ws work * arr hk hk0 * R /\
        Zmod.unsigned klen = Z.of_nat (List.length kb) /\ Zmod.unsigned dlen = Z.of_nat (List.length dm) /\
        Zmod.unsigned nlen = Z.of_nat (List.length nc) /\ Zmod.unsigned olen = Z.of_nat (List.length ot) /\
        Zmod.unsigned ilen = Z.of_nat (List.length img) /\
        List.length h0 = 64%nat /\ List.length pre = 128%nat /\
        List.length old = (96 + List.length dm + List.length nc + List.length ot)%nat /\
        128 + Z.of_nat (List.length old) < 2 ^ 32 /\ List.length obuf = 192%nat /\ List.length o0 = 64%nat /\
        List.length work = 1024%nat /\ List.length ks = 80%nat /\ vals ks = AizelinSB.Sha512.K /\
        List.length hk0 = 64%nat;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        M =* array scalar (bits.of_Z 32 4) d [key; klen; adom; dlen; an; nlen; ah; ao; olen; aimg; ilen] *
          arr key kb * arr adom dm * arr an nc * arr ah (EN.SHA512 img) * arr ao ot * arr aimg img *
          arr buf (zeros (128 + List.length (EN.message dm nc (EN.SHA512 img) ot))) * arr ob (zeros 192) *
          arr out (EN.HMAC kb (EN.message dm nc (EN.SHA512 img) ot)) * parr kp ks * arr ws (zeros 1024) *
          arr hk (zeros 64) * R /\
        Zmod.unsigned len = Z.of_nat (List.length (EN.message dm nc (EN.SHA512 img) ot)) }.

  Lemma attest_any_key_ok : program_logic_goal_for_function! attest_any_key.
  Proof.
    repeat straightline.
    match goal with Hm : context [array scalar] |- _ =>
      seprewrite_in (desc_image d key klen adom dlen an nlen ah ao olen aimg ilen) Hm;
      seprewrite_in (desc_layout d key klen adom dlen an nlen ah ao olen) Hm end.
    repeat straightline.
    subst c1. letexists. letexists. split.
    { repeat straightline. }
    assert (Hkl : Zmod.unsigned klen'0 = Z.of_nat (List.length kb)) by assumption.
    assert (Hd : Zmod.unsigned dlen = Z.of_nat (List.length dm)) by assumption.
    assert (Hn : Zmod.unsigned nlen = Z.of_nat (List.length nc)) by assumption.
    assert (Ho : Zmod.unsigned olen = Z.of_nat (List.length ot)) by assumption.
    assert (Hil : Zmod.unsigned ilen = Z.of_nat (List.length img)) by assumption.
    assert (Hh : List.length h0 = 64%nat) by assumption.
    assert (Hpre : List.length pre = 128%nat) by assumption.
    assert (Hol : List.length old = (96 + List.length dm + List.length nc + List.length ot)%nat) by assumption.
    assert (Hfit : 128 + Z.of_nat (List.length old) < 2 ^ 32) by assumption.
    assert (Hob : List.length obuf = 192%nat) by assumption.
    assert (Ho0 : List.length o0 = 64%nat) by assumption.
    assert (Hw : List.length work = 1024%nat) by assumption.
    assert (Hks : List.length ks = 80%nat) by assumption.
    assert (HK : vals ks = AizelinSB.Sha512.K) by assumption.
    assert (Hhk : List.length hk0 = 64%nat) by assumption.
    split; intros Hv.
    - assert (Hlong : (128 < List.length kb)%nat).
      { subst v. rewrite bits.unsigned_of_Z_small in Hv by lia.
        match type of Hv with context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b) end; [lia|]. exfalso. apply Hv. reflexivity. }
      destruct (ws_split work Hw) as (wsl & ssl & hsl & tbl & -> & Lws & Lss & Lhs & Ltb).
      match goal with Hm : context [array ptsto _ ws (of_pairs wsl ++ _)] |- _ =>
        seprewrite_in (ws_layout ws wsl ssl hsl tbl Lws Lss Lhs) Hm end.
      subst c0. repeat straightline.
      straightline_call.
      { refine (conj _ (conj Hkl (conj Hhk (conj Lws (conj Lss (conj Hks (conj Lhs (conj Ltb HK)))))))).
        ecancel_assumption. }
      intros (-> & -> & (k1 & Hk1) & h & wsl' & ssl' & hsl' & tbl' & Hm1 & Hmz & Lh & Lws' & Lss' & Lhs' & Ltb').
      assert (Eh : h = EN.SHA512 kb).
      { unfold EN.SHA512. change (List.map EN.zb kb) with (mz kb).
        rewrite <- (sha512_same (mz kb)). rewrite <- Hmz. symmetry. exact (map_bz_unsigned h). }
      subst h.
      seprewrite_in (iff1_sym (ws_layout ws wsl' ssl' hsl' tbl' Lws' Lss' Lhs')) Hm1.
      assert (Lw1 : List.length (of_pairs wsl' ++ (of_pairs ssl' ++ (of_pairs hsl' ++ tbl'))) = 1024%nat).
      { rewrite !length_app, !of_pairs_length, Lws', Lss', Lhs', Ltb'. reflexivity. }
      try subst c. repeat straightline.
      try subst c4. repeat straightline.
      assert (L64 : Zmod.unsigned (bits.of_Z 32 64) = Z.of_nat (List.length (EN.SHA512 kb)))
        by (rewrite EN.SHA512_length; apply bits.unsigned_of_Z_small; lia).
      match goal with Hm : context [scalar32 d hk] |- _ =>
        seprewrite_in (iff1_sym (desc_layout d hk (bits.of_Z 32 64) adom dlen an nlen ah ao olen)) Hm end.
      match goal with Hm : context [array scalar _ d _] |- _ =>
        seprewrite_in (iff1_sym (desc_image d hk (bits.of_Z 32 64) adom dlen an nlen ah ao olen aimg ilen)) Hm end.
      straightline_call.
      { refine (conj _ (conj L64 (conj Hd (conj Hn (conj Ho (conj Hil (conj _ (conj Hh (conj Hpre (conj Hol (conj Hfit
          (conj Hob (conj Ho0 (conj Lw1 (conj Hks HK))))))))))))))).
        - ecancel_assumption.
        - rewrite EN.SHA512_length. lia. }
      intros (len & -> & -> & (k2 & Hk2) & Hm2 & Hlen).
      repeat straightline.
      match goal with Hm : context [array scalar _ d _] |- _ =>
        seprewrite_in (desc_image d hk (bits.of_Z 32 64) adom dlen an nlen ah ao olen aimg ilen) Hm;
        seprewrite_in (desc_layout d hk (bits.of_Z 32 64) adom dlen an nlen ah ao olen) Hm end.
      repeat straightline.
      straightline_call.
      { split; [ecancel_assumption|]. exact L64. }
      intros (-> & -> & (k3 & Hk3) & Hm3).
      repeat straightline.
      split. { subst. repeat first [exists []; reflexivity | apply suffix_cons | apply suffix_app]. }
      split; [|exact Hlen].
      coqutil.Map.SeparationLogic.seprewrite (desc_image d key klen'0 adom dlen an nlen ah ao olen aimg ilen).
      coqutil.Map.SeparationLogic.seprewrite (desc_layout d key klen'0 adom dlen an nlen ah ao olen).
      rewrite EN.SHA512_length in *.
      rewrite (HMAC_long_key kb _ Hlong).
      ecancel_assumption.
    - assert (Hshort : (List.length kb <= 128)%nat).
      { subst v. rewrite bits.unsigned_of_Z_small in Hv by lia.
        match type of Hv with context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b) end; [|lia]. discriminate Hv. }
      repeat straightline.
      try subst c4. repeat straightline.
      match goal with Hm : context [scalar32 d key] |- _ =>
        seprewrite_in (iff1_sym (desc_layout d key klen'0 adom dlen an nlen ah ao olen)) Hm end.
      match goal with Hm : context [array scalar _ d _] |- _ =>
        seprewrite_in (iff1_sym (desc_image d key klen'0 adom dlen an nlen ah ao olen aimg ilen)) Hm end.
      straightline_call.
      { refine (conj _ (conj Hkl (conj Hd (conj Hn (conj Ho (conj Hil (conj _ (conj Hh (conj Hpre (conj Hol (conj Hfit
          (conj Hob (conj Ho0 (conj Hw (conj Hks HK))))))))))))))).
        - ecancel_assumption.
        - exact Hshort. }
      intros (len & -> & -> & (k2 & Hk2) & Hm2 & Hlen).
      repeat straightline.
      match goal with Hm : context [array scalar _ d _] |- _ =>
        seprewrite_in (desc_image d key klen'0 adom dlen an nlen ah ao olen aimg ilen) Hm;
        seprewrite_in (desc_layout d key klen'0 adom dlen an nlen ah ao olen) Hm end.
      repeat straightline.
      straightline_call.
      { split; [ecancel_assumption|]. rewrite Hhk. apply bits.unsigned_of_Z_small. lia. }
      intros (-> & -> & (k3 & Hk3) & Hm3).
      repeat straightline.
      split. { subst. repeat first [exists []; reflexivity | apply suffix_cons | apply suffix_app]. }
      split; [|exact Hlen].
      coqutil.Map.SeparationLogic.seprewrite (desc_image d key klen'0 adom dlen an nlen ah ao olen aimg ilen).
      coqutil.Map.SeparationLogic.seprewrite (desc_layout d key klen'0 adom dlen an nlen ah ao olen).
      rewrite Hhk in *.
      ecancel_assumption.
  Qed.
End WithParameters.

Print Assumptions attest_any_key_ok.
