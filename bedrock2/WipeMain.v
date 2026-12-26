(** Correction de l'effacement (WipeCode.v) : même tag et même longueur qu'[attest_report], et [buf], [ob], [ws]
    ne contiennent que des zéros au retour. *)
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
From AizelinHmac Require Import HmacCode HmacMain ReportCode ReportMain WipeCode.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

(** [n] octets nuls. *)
Definition zeros (n : nat) : list Init.Byte.byte := repeat Byte.x00 n.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.
  Local Notation arr := (array ptsto (bits.of_Z 32 1)).
  Local Existing Instance spec_of_attest_report.

  Global Instance spec_of_wipe_byte : spec_of "wipe_byte" :=
    fnspec! "wipe_byte" p t / (d : list Init.Byte.byte) (j : nat) R,
    { requires k tr m := m =* arr p d * R /\ (j < List.length d)%nat /\ Zmod.unsigned t = Z.of_nat j;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\ M =* arr p (setnth j Byte.x00 d) * R }.

  Lemma wipe_byte_ok : program_logic_goal_for_function! wipe_byte.
  Proof.
    repeat straightline.
    assert (Ht : Zmod.unsigned t = Z.of_nat j) by assumption.
    assert (Et : t = bits.of_Z 32 (Z.of_nat j)) by (rewrite <-(Zmod.of_Z_unsigned t), Ht; reflexivity).
    assert (Hjd : (j < List.length d)%nat) by assumption.
    subst t.
    seprewrite_in (bget p d j Hjd) H.
    repeat straightline.
    split. { close_trace. }
    repeat match goal with x := _ : bits 32 |- _ => subst x end.
    assert (Hx : byte.of_Z (Zmod.unsigned (bits.of_Z 32 0)) = Byte.x00) by reflexivity.
    rewrite ?Hx in *.
    coqutil.Map.SeparationLogic.seprewrite (bset p d j Byte.x00 Hjd).
    ecancel_assumption.
  Qed.

  Global Instance spec_of_wipe : spec_of "wipe" :=
    fnspec! "wipe" p n / (d : list Init.Byte.byte) R,
    { requires k tr m := m =* arr p d * R /\ Zmod.unsigned n = Z.of_nat (List.length d);
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\ M =* arr p (zeros (List.length d)) * R }.

  Lemma wipe_ok : program_logic_goal_for_function! wipe.
  Proof.
    repeat straightline.
    set (s := zeros (List.length d)).
    assert (Ls : List.length s = List.length d) by apply repeat_length.
    assert (Hl : List.length d = List.length s) by (symmetry; exact Ls).
    assert (Hn : Zmod.unsigned n = Z.of_nat (List.length s)) by (rewrite Ls; assumption).
    assert (HN : Z.of_nat (List.length s) < 2 ^ 32) by (pose proof (uns_range n); lia).
    assert (En : n = bits.of_Z 32 (Z.of_nat (List.length s))) by (rewrite <-(Zmod.of_Z_unsigned n), Hn; reflexivity).
    eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
      refine (while_counter_var functions _ _ "n" (List.length s)
        (fun j m' => (arr p (firstn j s ++ skipn j d) * R)%sep m')
        HN ?[Hb1] ltac:(discriminate) ?[Hstep1] _ _ _ 0%nat ltac:(lia) ?[Hinit1])].
    4: { cbn [firstn skipn app]. ecancel_assumption. }
    3: { intros j mA kA trA Hj Hm.
      assert (Lc : List.length (firstn j s ++ skipn j d) = List.length s)
        by (rewrite length_app, length_firstn, length_skipn; lia).
      repeat straightline.
      straightline_call.
      { refine (conj _ (conj _ _)).
        - ecancel_assumption.
        - instantiate (1 := j). lia.
        - apply bits.unsigned_of_Z_small. lia. }
      intros (-> & -> & (k1 & Hk1) & Hm1).
      repeat straightline.
      split. { trace_vars. close_trace. }
      split; [reflexivity|].
      split.
      { repeat match goal with x := map.put _ "t" _ |- _ => subst x end.
        repeat match goal with x := (_ + _)%Zmod |- _ => subst x end.
        rewrite map.put_put_same. rewrite of_nat_S. reflexivity. }
      assert (Hz : Byte.x00 = nth j s dbyte)
        by (symmetry; apply nth_error_nth, nth_error_repeat; lia).
      rewrite Hz in Hm1.
      rewrite setnth_prefix in Hm1 by lia. ecancel_assumption. }
    2: { subst n. cbn. reflexivity. }
    cbv [Morphisms.pointwise_relation Basics.impl].
    intros kq tq mq lq ((kx & Hkx) & -> & -> & Hm).
    rewrite firstn_all2 in Hm by lia. rewrite skipn_all2 in Hm by lia. rewrite app_nil_r in Hm.
    repeat straightline.
    split. { trace_vars. subst. close_trace. }
    ecancel_assumption.
  Qed.

  Global Instance spec_of_attest_report_wiped : spec_of "attest_report_wiped" :=
    fnspec! "attest_report_wiped" d buf ob out kp ws /
        (key klen adom dlen an nlen ah ao olen : word) (kb dm nc hs ot pre old obuf o0 work : list Init.Byte.byte)
        (ks : list (word * word)) R ~> len,
    { requires k tr m := m =* array scalar (bits.of_Z 32 4) d [key; klen; adom; dlen; an; nlen; ah; ao; olen] *
          arr key kb * arr adom dm * arr an nc * arr ah hs * arr ao ot * arr buf (pre ++ old) * arr ob obuf *
          arr out o0 * parr kp ks * arr ws work * R /\
        Zmod.unsigned klen = Z.of_nat (List.length kb) /\ Zmod.unsigned dlen = Z.of_nat (List.length dm) /\
        Zmod.unsigned nlen = Z.of_nat (List.length nc) /\ Zmod.unsigned olen = Z.of_nat (List.length ot) /\
        (List.length kb <= 128)%nat /\ List.length hs = 64%nat /\ List.length pre = 128%nat /\
        List.length old = (96 + List.length dm + List.length nc + List.length ot)%nat /\
        128 + Z.of_nat (List.length old) < 2 ^ 32 /\ List.length obuf = 192%nat /\ List.length o0 = 64%nat /\
        List.length work = 1024%nat /\ List.length ks = 80%nat /\ vals ks = AizelinSB.Sha512.K;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        M =* array scalar (bits.of_Z 32 4) d [key; klen; adom; dlen; an; nlen; ah; ao; olen] *
          arr key kb * arr adom dm * arr an nc * arr ah hs * arr ao ot *
          arr buf (zeros (128 + List.length (EN.message dm nc hs ot))) * arr ob (zeros 192) *
          arr out (EN.HMAC kb (EN.message dm nc hs ot)) * parr kp ks * arr ws (zeros 1024) * R /\
        Zmod.unsigned len = Z.of_nat (List.length (EN.message dm nc hs ot)) }.

  Local Existing Instance spec_of_wipe.

  Lemma attest_report_wiped_ok : program_logic_goal_for_function! attest_report_wiped.
  Proof.
    repeat straightline.
    assert (Hh : List.length hs = 64%nat) by assumption.
    assert (Hpre : List.length pre = 128%nat) by assumption.
    assert (Hol : List.length old = (96 + List.length dm + List.length nc + List.length ot)%nat) by assumption.
    assert (Hfit : 128 + Z.of_nat (List.length old) < 2 ^ 32) by assumption.
    straightline_call.
    { split; [ecancel_assumption|]. repeat split; eassumption. }
    intros (len & -> & -> & (k1 & Hk1) & pre' & obuf' & tag & work' & Hm1 & Lp & Lob & Lt & Lw & Hlen & Htag).
    repeat straightline.
    set (msg := EN.message dm nc hs ot) in *.
    assert (Lm : List.length msg = List.length old) by (subst msg; rewrite message_length, Hol by exact Hh; reflexivity).
    assert (Lb : List.length (pre' ++ msg) = (128 + List.length msg)%nat) by (rewrite length_app, Lp; reflexivity).
    assert (L128 : Zmod.unsigned (len + bits.of_Z 32 128)%Zmod = Z.of_nat (List.length (pre' ++ msg))).
    { rewrite Zmod.unsigned_add, Hlen, bits.unsigned_of_Z_small by lia. rewrite Z.mod_small by lia. lia. }
    straightline_call.
    { refine (conj _ L128). ecancel_assumption. }
    intros (-> & -> & (k2 & Hk2) & Hm2).
    repeat straightline.
    assert (L192 : Zmod.unsigned (bits.of_Z 32 192) = Z.of_nat (List.length obuf'))
      by (rewrite Lob; apply bits.unsigned_of_Z_small; lia).
    straightline_call.
    { refine (conj _ L192). ecancel_assumption. }
    intros (-> & -> & (k3 & Hk3) & Hm3).
    repeat straightline.
    assert (L1024 : Zmod.unsigned (bits.of_Z 32 1024) = Z.of_nat (List.length work'))
      by (rewrite Lw; apply bits.unsigned_of_Z_small; lia).
    straightline_call.
    { refine (conj _ L1024). ecancel_assumption. }
    intros (-> & -> & (k4 & Hk4) & Hm4).
    repeat straightline.
    split. { trace_vars. subst. close_trace. }
    split; [|exact Hlen].
    rewrite Lb, Lob, Lw in Hm4. ecancel_assumption.
  Qed.
End WithParameters.

Print Assumptions wipe_byte_ok.
Print Assumptions wipe_ok.
Print Assumptions attest_report_wiped_ok.
