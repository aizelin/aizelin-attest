(** Correction de [attest_measured] (MeasureCode.v) : la zone [h] reçoit SHA-512 de l'image présente en mémoire,
    et le message signé par [attest_report] porte cette empreinte. L'image n'est pas modifiée. *)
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
From AizelinHmac Require Import HmacCode HmacMain ReportCode ReportMain MeasureCode.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.
  Local Notation arr := (array ptsto (bits.of_Z 32 1)).
  Local Existing Instance Sha512Main.spec_of_sha512_len.
  Local Existing Instance spec_of_attest_report.

  (** Le descripteur : les neuf mots du rapport, puis l'adresse et la longueur de l'image. *)
  Lemma desc_image (d w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : word) :
    Lift1Prop.iff1 (array scalar (bits.of_Z 32 4) d [w0; w1; w2; w3; w4; w5; w6; w7; w8; w9; w10])
      (sep (array scalar (bits.of_Z 32 4) d [w0; w1; w2; w3; w4; w5; w6; w7; w8])
         (sep (scalar32 (Zmod.add d (bits.of_Z 32 36)) w9) (scalar32 (Zmod.add d (bits.of_Z 32 40)) w10))).
  Proof.
    cbn [array]. rewrite !addr_add.
    change (Zmod.unsigned (bits.of_Z 32 4)) with 4.
    cbn [Z.add Z.mul Pos.add Pos.mul Pos.succ Pos.add_carry].
    cancel. cbn [seps]. reflexivity.
  Qed.

  Global Instance spec_of_attest_measured : spec_of "attest_measured" :=
    fnspec! "attest_measured" d buf ob out kp ws /
        (key klen adom dlen an nlen ah ao olen aimg ilen : word)
        (kb dm nc h0 ot img pre old obuf o0 work : list Init.Byte.byte) (ks : list (word * word)) R ~> len,
    { requires k tr m := m =* array scalar (bits.of_Z 32 4) d [key; klen; adom; dlen; an; nlen; ah; ao; olen; aimg; ilen] *
          arr key kb * arr adom dm * arr an nc * arr ah h0 * arr ao ot * arr aimg img * arr buf (pre ++ old) *
          arr ob obuf * arr out o0 * parr kp ks * arr ws work * R /\
        Zmod.unsigned klen = Z.of_nat (List.length kb) /\ Zmod.unsigned dlen = Z.of_nat (List.length dm) /\
        Zmod.unsigned nlen = Z.of_nat (List.length nc) /\ Zmod.unsigned olen = Z.of_nat (List.length ot) /\
        Zmod.unsigned ilen = Z.of_nat (List.length img) /\
        (List.length kb <= 128)%nat /\ List.length h0 = 64%nat /\ List.length pre = 128%nat /\
        List.length old = (96 + List.length dm + List.length nc + List.length ot)%nat /\
        128 + Z.of_nat (List.length old) < 2 ^ 32 /\ List.length obuf = 192%nat /\ List.length o0 = 64%nat /\
        List.length work = 1024%nat /\ List.length ks = 80%nat /\ vals ks = AizelinSB.Sha512.K;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        exists pre' obuf' tag work',
          M =* array scalar (bits.of_Z 32 4) d [key; klen; adom; dlen; an; nlen; ah; ao; olen; aimg; ilen] *
            arr key kb * arr adom dm * arr an nc * arr ah (EN.SHA512 img) * arr ao ot * arr aimg img *
            arr buf (pre' ++ EN.message dm nc (EN.SHA512 img) ot) * arr ob obuf' * arr out tag * parr kp ks *
            arr ws work' * R /\
          List.length pre' = 128%nat /\ List.length obuf' = 192%nat /\ List.length tag = 64%nat /\
          List.length work' = 1024%nat /\
          Zmod.unsigned len = Z.of_nat (List.length (EN.message dm nc (EN.SHA512 img) ot)) /\
          tag = EN.HMAC kb (EN.message dm nc (EN.SHA512 img) ot) }.

  Lemma measured_ok : program_logic_goal_for_function! attest_measured.
  Proof.
    repeat straightline.
    assert (Hkl : Zmod.unsigned klen = Z.of_nat (List.length kb)) by assumption.
    assert (Hd : Zmod.unsigned dlen = Z.of_nat (List.length dm)) by assumption.
    assert (Hn : Zmod.unsigned nlen = Z.of_nat (List.length nc)) by assumption.
    assert (Ho : Zmod.unsigned olen = Z.of_nat (List.length ot)) by assumption.
    assert (Hil : Zmod.unsigned ilen = Z.of_nat (List.length img)) by assumption.
    assert (Hk : (List.length kb <= 128)%nat) by assumption.
    assert (Hh : List.length h0 = 64%nat) by assumption.
    assert (Hpre : List.length pre = 128%nat) by assumption.
    assert (Hol : List.length old = (96 + List.length dm + List.length nc + List.length ot)%nat) by assumption.
    assert (Hfit : 128 + Z.of_nat (List.length old) < 2 ^ 32) by assumption.
    assert (Hob : List.length obuf = 192%nat) by assumption.
    assert (Ho0 : List.length o0 = 64%nat) by assumption.
    assert (Hw : List.length work = 1024%nat) by assumption.
    assert (Hks : List.length ks = 80%nat) by assumption.
    assert (HK : vals ks = AizelinSB.Sha512.K) by assumption.
    destruct (ws_split work Hw) as (wsl & ssl & hsl & tbl & -> & Lws & Lss & Lhs & Ltb).
    match goal with Hm : context [array scalar] |- _ =>
      seprewrite_in (desc_image d key klen adom dlen an nlen ah ao olen aimg ilen) Hm;
      seprewrite_in (desc_layout d key klen adom dlen an nlen ah ao olen) Hm end.
    match goal with Hm : context [array ptsto _ ws (of_pairs wsl ++ _)] |- _ =>
      seprewrite_in (ws_layout ws wsl ssl hsl tbl Lws Lss Lhs) Hm end.
    repeat straightline.
    straightline_call.
    { refine (conj _ (conj Hil (conj Hh (conj Lws (conj Lss (conj Hks (conj Lhs (conj Ltb HK)))))))).
      ecancel_assumption. }
    intros (-> & -> & (k1 & Hk1) & h & wsl' & ssl' & hsl' & tbl' & Hm1 & Hmz & Lh & Lws' & Lss' & Lhs' & Ltb').
    assert (Eh : h = EN.SHA512 img).
    { unfold EN.SHA512. change (List.map EN.zb img) with (mz img).
      rewrite <- (sha512_same (mz img)).
      rewrite <- Hmz. symmetry. exact (map_bz_unsigned h). }
    subst h.
    seprewrite_in (iff1_sym (ws_layout ws wsl' ssl' hsl' tbl' Lws' Lss' Lhs')) Hm1.
    seprewrite_in (iff1_sym (desc_layout d key klen adom dlen an nlen ah ao olen)) Hm1.
    assert (Lw1 : List.length (of_pairs wsl' ++ (of_pairs ssl' ++ (of_pairs hsl' ++ tbl'))) = 1024%nat).
    { rewrite !length_app, !of_pairs_length, Lws', Lss', Lhs', Ltb'. reflexivity. }
    repeat straightline.
    straightline_call.
    { refine (conj _ (conj Hkl (conj Hd (conj Hn (conj Ho (conj Hk (conj Lh (conj Hpre (conj Hol (conj Hfit
        (conj Hob (conj Ho0 (conj Lw1 (conj Hks HK)))))))))))))). ecancel_assumption. }
    intros (len & -> & -> & (k2 & Hk2) & pre' & obuf' & tag & work' & Hm2 & Lp & Lob' & Lt & Lw' & Hlen & Htag).
    repeat straightline.
    split. { trace_vars. subst. close_trace. }
    exists pre', obuf', tag, work'.
    split; [|repeat split; assumption].
    coqutil.Map.SeparationLogic.seprewrite (desc_image d key klen adom dlen an nlen ah ao olen aimg ilen).
    ecancel_assumption.
  Qed.
End WithParameters.

Print Assumptions measured_ok.
