(** Correction d'[attest_measured_wiped] (FullCode.v) : la zone [h] reçoit SHA-512 de l'image présente en mémoire,
    le tag porte sur le message contenant cette empreinte, [buf], [ob], [ws] ne contiennent que des zéros au retour,
    et ni l'image ni la clé ne sont modifiées. *)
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
From AizelinHmac Require Import HmacCode HmacMain ReportCode ReportMain MeasureCode MeasureMain WipeCode WipeMain FullCode.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.
  Local Notation arr := (array ptsto (bits.of_Z 32 1)).
  Local Existing Instance spec_of_attest_measured.
  Local Existing Instance spec_of_wipe.

  Global Instance spec_of_attest_measured_wiped : spec_of "attest_measured_wiped" :=
    fnspec! "attest_measured_wiped" d buf ob out kp ws /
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
        M =* array scalar (bits.of_Z 32 4) d [key; klen; adom; dlen; an; nlen; ah; ao; olen; aimg; ilen] *
          arr key kb * arr adom dm * arr an nc * arr ah (EN.SHA512 img) * arr ao ot * arr aimg img *
          arr buf (zeros (128 + List.length (EN.message dm nc (EN.SHA512 img) ot))) * arr ob (zeros 192) *
          arr out (EN.HMAC kb (EN.message dm nc (EN.SHA512 img) ot)) * parr kp ks * arr ws (zeros 1024) * R /\
        Zmod.unsigned len = Z.of_nat (List.length (EN.message dm nc (EN.SHA512 img) ot)) }.

  Lemma attest_measured_wiped_ok : program_logic_goal_for_function! attest_measured_wiped.
  Proof.
    repeat straightline.
    assert (Hpre : List.length pre = 128%nat) by assumption.
    assert (Hol : List.length old = (96 + List.length dm + List.length nc + List.length ot)%nat) by assumption.
    assert (Hfit : 128 + Z.of_nat (List.length old) < 2 ^ 32) by assumption.
    straightline_call.
    { split; [ecancel_assumption|]. repeat split; eassumption. }
    intros (len & -> & -> & (k1 & Hk1) & pre' & obuf' & tag & work' & Hm1 & Lp & Lob & Lt & Lw & Hlen & Htag).
    repeat straightline.
    set (hs := EN.SHA512 img) in *.
    assert (Hh : List.length hs = 64%nat) by apply EN.SHA512_length.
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

Print Assumptions attest_measured_wiped_ok.
