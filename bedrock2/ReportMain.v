(** Correction de [attest_report] (ReportCode.v) : le tampon reçoit [Encodage.message], et le tag est [Encodage.HMAC]. *)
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
From AizelinHmac Require Import HmacCode HmacMain ReportCode.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Module EN := Attest.Encodage.

Lemma bz_byte (b : Init.Byte.byte) : EN.bz (byte.unsigned b) = b.
Proof. exact (EN.bz_zb b). Qed.

Lemma map_bz_unsigned (l : list Init.Byte.byte) : List.map EN.bz (List.map byte.unsigned l) = l.
Proof. rewrite map_map. rewrite <- (map_id l) at 2. apply map_ext, bz_byte. Qed.

(** Une longueur sur 32 bits : les quatre octets hauts de [len8] sont nuls. *)
Lemma len8_high (k : nat) : Z.of_nat k < 2 ^ 32 ->
  EN.len8 k = [EN.bz 0; EN.bz 0; EN.bz 0; EN.bz 0] ++ List.map EN.bz (AizelinSB.Sha512.be_bytes (Z.of_nat k) 4).
Proof.
  intros H. unfold EN.len8. rewrite <- HmacMain.be_bytes_same. cbn [AizelinSB.Sha512.be_bytes].
  set (z := Z.of_nat k) in *. assert (Hz : 0 <= z) by (subst z; lia). rewrite !Z.div_div by lia. cbn [app].
  repeat match goal with |- context [z / ?d] => let v := eval vm_compute in d in progress change d with v end.
  rewrite (Z.div_small z 4294967296), (Z.div_small z 1099511627776), (Z.div_small z 281474976710656),
    (Z.div_small z 72057594037927936) by lia.
  reflexivity.
Qed.

Lemma message_length (dm nc hs ot : list Init.Byte.byte) : List.length hs = 64%nat ->
  List.length (EN.message dm nc hs ot) = (96 + List.length dm + List.length nc + List.length ot)%nat.
Proof. intros H. unfold EN.message, EN.header. rewrite !length_app, !EN.len8_length. lia. Qed.

Ltac subs := repeat match goal with x := _ : bits 32 |- _ => subst x end.
Ltac after_call :=
  let k1 := fresh "k1" in let Hk := fresh "Hk" in let Hm := fresh "Hm" in
  intros (-> & -> & (k1 & Hk) & Hm); repeat straightline.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.
  Local Notation arr := (array ptsto (bits.of_Z 32 1)).
  Local Existing Instance Sha512Tail.spec_of_put_be32.

  Lemma cut2 (a a' : word) (l1 l2 : list Init.Byte.byte) :
    a' = Zmod.add a (bits.of_Z 32 (Z.of_nat (List.length l1))) ->
    Lift1Prop.iff1 (arr a (l1 ++ l2)) (sep (arr a l1) (arr a' l2)).
  Proof.
    intros ->. etransitivity; [apply array_append|].
    rewrite unit_size, Z.mul_1_l. reflexivity.
  Qed.

  Global Instance spec_of_put_len8 : spec_of "put_len8" :=
    fnspec! "put_len8" p v / (old : list Init.Byte.byte) (j : nat) R,
    { requires k tr m := m =* arr p old * R /\ List.length old = 8%nat /\ Zmod.unsigned v = Z.of_nat j;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\ M =* arr p (EN.len8 j) * R }.

  Lemma put_len8_ok : program_logic_goal_for_function! put_len8.
  Proof.
    repeat straightline.
    assert (Hv : Zmod.unsigned v = Z.of_nat j) by assumption.
    assert (Hj : Z.of_nat j < 2 ^ 32) by (pose proof (uns_range v); lia).
    assert (Hl : List.length old = 8%nat) by assumption.
    do 8 (destruct old as [|? old]; [discriminate Hl|]).
    destruct old; [|discriminate Hl].
    match goal with Hm : context [array ptsto _ p (?b0 :: ?b1 :: ?b2 :: ?b3 :: ?l)] |- _ =>
      change (b0 :: b1 :: b2 :: b3 :: l) with ([b0; b1; b2; b3] ++ l) in Hm;
      seprewrite_in (cut2 p (Zmod.add p (bits.of_Z 32 4)) [b0; b1; b2; b3] l eq_refl) Hm end.
    match goal with Hm : context [array ptsto ?sz (Zmod.add p (bits.of_Z 32 4)) ?t] |- _ =>
      set (hi := array ptsto sz (Zmod.add p (bits.of_Z 32 4)) t) in Hm end.
    do 4 match goal with Hm : context [array ptsto _ _ (_ :: _)] |- _ => seprewrite_in (array_cons (mem := mem) ptsto (bits.of_Z 32 1)) Hm end.
    match goal with Hm : context [array ptsto _ _ nil] |- _ => seprewrite_in (array_nil (mem := mem) ptsto (bits.of_Z 32 1)) Hm end.
    subst hi.
    match goal with Hm : context [ptsto p _] |- _ => rewrite !addr_add in Hm; change (1 + 1) with 2 in Hm; change (1 + 2) with 3 in Hm end.
    repeat straightline.
    straightline_call.
    { subst a a0 a1. ecancel_assumption. }
    intros (-> & -> & (k1 & Hk1) & c0 & c1 & c2 & c3 & Hm1 & Hc).
    repeat straightline.
    split. { trace_vars. close_trace. }
    rewrite len8_high by exact Hj. rewrite <- Hv, <- Hc, map_bz_unsigned.
    repeat match goal with x := _ : word |- _ => subst x end.
    match goal with |- context [array ptsto _ p ?l] =>
      change l with ([EN.bz 0; EN.bz 0; EN.bz 0; EN.bz 0] ++ [c0; c1; c2; c3]) end.
    coqutil.Map.SeparationLogic.seprewrite (cut2 p (Zmod.add p (bits.of_Z 32 4)) [EN.bz 0; EN.bz 0; EN.bz 0; EN.bz 0] [c0; c1; c2; c3] eq_refl).
    do 4 coqutil.Map.SeparationLogic.seprewrite (array_cons (mem := mem) ptsto (bits.of_Z 32 1)).
    coqutil.Map.SeparationLogic.seprewrite (array_nil (mem := mem) ptsto (bits.of_Z 32 1)).
    rewrite ?addr_add. change (1 + 1) with 2. change (1 + 2) with 3.
    change (byte.of_Z (Zmod.unsigned (Zmod.of_Z (2 ^ 32) 0))) with (EN.bz 0) in Hm1.
    ecancel_assumption.
  Qed.

  Global Instance spec_of_copy_byte : spec_of "copy_byte" :=
    fnspec! "copy_byte" dst src t / (d s : list Init.Byte.byte) (j : nat) R,
    { requires k tr m := m =* arr dst d * arr src s * R /\
        (j < List.length d)%nat /\ (j < List.length s)%nat /\ Zmod.unsigned t = Z.of_nat j;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\ M =* arr dst (setnth j (nth j s dbyte) d) * arr src s * R }.

  Lemma copy_byte_ok : program_logic_goal_for_function! copy_byte.
  Proof.
    repeat straightline.
    assert (Ht : Zmod.unsigned t = Z.of_nat j) by assumption.
    assert (Et : t = bits.of_Z 32 (Z.of_nat j)) by (rewrite <-(Zmod.of_Z_unsigned t), Ht; reflexivity).
    assert (Hjs : (j < List.length s)%nat) by assumption.
    assert (Hjd : (j < List.length d)%nat) by assumption.
    subst t.
    seprewrite_in (bget src s j Hjs) H.
    seprewrite_in (bget dst d j Hjd) H.
    repeat straightline.
    split. { close_trace. }
    repeat match goal with x := _ : bits 32 |- _ => subst x end.
    assert (Hx : forall b : Init.Byte.byte,
      byte.of_Z (Zmod.unsigned (bits.of_Z 32 (byte.unsigned b))) = b).
    { intros b. pose proof (byte.unsigned_range b). rewrite bits.unsigned_of_Z_small by lia. apply byte.of_Z_unsigned. }
    rewrite ?Hx in *.
    coqutil.Map.SeparationLogic.seprewrite (bset dst d j (nth j s dbyte) Hjd).
    coqutil.Map.SeparationLogic.seprewrite (bget src s j Hjs).
    ecancel_assumption.
  Qed.

  Global Instance spec_of_copy_bytes : spec_of "copy_bytes" :=
    fnspec! "copy_bytes" dst src n / (d s : list Init.Byte.byte) R,
    { requires k tr m := m =* arr dst d * arr src s * R /\
        List.length d = List.length s /\ Zmod.unsigned n = Z.of_nat (List.length s);
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\ M =* arr dst s * arr src s * R }.

  Lemma copy_bytes_ok : program_logic_goal_for_function! copy_bytes.
  Proof.
    repeat straightline.
    assert (Hn : Zmod.unsigned n = Z.of_nat (List.length s)) by assumption.
    assert (Hl : List.length d = List.length s) by assumption.
    assert (HN : Z.of_nat (List.length s) < 2 ^ 32) by (pose proof (uns_range n); lia).
    assert (En : n = bits.of_Z 32 (Z.of_nat (List.length s))) by (rewrite <-(Zmod.of_Z_unsigned n), Hn; reflexivity).
    eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
      refine (while_counter_var functions _ _ "n" (List.length s)
        (fun j m' => (arr dst (firstn j s ++ skipn j d) * (arr src s * R))%sep m')
        HN ?[Hb1] ltac:(discriminate) ?[Hstep1] _ _ _ 0%nat ltac:(lia) ?[Hinit1])].
    4: { cbn [firstn skipn app]. ecancel_assumption. }
    3: { intros j mA kA trA Hj Hm.
      assert (Lc : List.length (firstn j s ++ skipn j d) = List.length s)
        by (rewrite length_app, length_firstn, length_skipn; lia).
      repeat straightline.
      straightline_call.
      { refine (conj _ (conj _ (conj _ _))).
        - ecancel_assumption.
        - instantiate (1 := j). lia.
        - exact Hj.
        - apply bits.unsigned_of_Z_small. lia. }
      intros (-> & -> & (k1 & Hk1) & Hm1).
      repeat straightline.
      split. { trace_vars. close_trace. }
      split; [reflexivity|].
      split.
      { repeat match goal with x := map.put _ "t" _ |- _ => subst x end.
        repeat match goal with x := (_ + _)%Zmod |- _ => subst x end.
        rewrite map.put_put_same. rewrite of_nat_S. reflexivity. }
      rewrite setnth_prefix in Hm1 by lia. ecancel_assumption. }
    2: { subst n. cbn. reflexivity. }
    cbv [Morphisms.pointwise_relation Basics.impl].
    intros kq tq mq lq ((kx & Hkx) & -> & -> & Hm).
    rewrite firstn_all2 in Hm by lia. rewrite skipn_all2 in Hm by lia. rewrite app_nil_r in Hm.
    repeat straightline.
    split. { trace_vars. subst. close_trace. }
    ecancel_assumption.
  Qed.

  (** Les huit morceaux du message, aux adresses que calcule [report_msg]. *)
  Lemma msg_layout (p p1 p2 q p3 p4 r r8 : word) (dl nl : nat) (a1 a2 a3 a4 a5 a6 a7 a8 : list Init.Byte.byte) :
    p1 = Zmod.add p (bits.of_Z 32 8) -> p2 = Zmod.add p1 (bits.of_Z 32 (Z.of_nat dl)) ->
    q = Zmod.add p2 (bits.of_Z 32 8) -> p3 = Zmod.add p2 (bits.of_Z 32 16) ->
    p4 = Zmod.add p3 (bits.of_Z 32 (Z.of_nat nl)) -> r = Zmod.add p4 (bits.of_Z 32 64) ->
    r8 = Zmod.add p4 (bits.of_Z 32 72) ->
    List.length a1 = 8%nat -> List.length a2 = dl -> List.length a3 = 8%nat -> List.length a4 = 8%nat ->
    List.length a5 = nl -> List.length a6 = 64%nat -> List.length a7 = 8%nat ->
    Lift1Prop.iff1 (arr p (a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8))
      (sep (arr p a1) (sep (arr p1 a2) (sep (arr p2 a3) (sep (arr q a4) (sep (arr p3 a5) (sep (arr p4 a6)
        (sep (arr r a7) (arr r8 a8)))))))).
  Proof.
    intros E1 E2 E3 E4 E5 E6 E7 L1 L2 L3 L4 L5 L6 L7.
    rewrite (cut2 p p1 a1) by (rewrite L1; exact E1).
    rewrite (cut2 p1 p2 a2) by (rewrite L2; exact E2).
    rewrite (cut2 p2 q a3) by (rewrite L3; exact E3).
    rewrite (cut2 q p3 a4) by (rewrite L4; change (Z.of_nat 8) with 8; rewrite E3, E4, addr_add; reflexivity).
    rewrite (cut2 p3 p4 a5) by (rewrite L5; exact E5).
    rewrite (cut2 p4 r a6) by (rewrite L6; exact E6).
    rewrite (cut2 r r8 a7) by (rewrite L7; change (Z.of_nat 8) with 8; rewrite E6, E7, addr_add; reflexivity).
    reflexivity.
  Qed.

  Global Instance spec_of_report_msg : spec_of "report_msg" :=
    fnspec! "report_msg" p adom dlen an nlen ah ao olen / (old dm nc hs ot : list Init.Byte.byte) R,
    { requires k tr m := m =* arr p old * arr adom dm * arr an nc * arr ah hs * arr ao ot * R /\
        Zmod.unsigned dlen = Z.of_nat (List.length dm) /\ Zmod.unsigned nlen = Z.of_nat (List.length nc) /\
        Zmod.unsigned olen = Z.of_nat (List.length ot) /\ List.length hs = 64%nat /\
        List.length old = (96 + List.length dm + List.length nc + List.length ot)%nat /\
        Z.of_nat (List.length old) < 2 ^ 32;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        M =* arr p (EN.message dm nc hs ot) * arr adom dm * arr an nc * arr ah hs * arr ao ot * R }.

  Lemma take_split (n : nat) (l : list Init.Byte.byte) : (n <= List.length l)%nat ->
    exists a b, l = a ++ b /\ List.length a = n /\ List.length b = (List.length l - n)%nat.
  Proof.
    intros H. exists (firstn n l), (skipn n l).
    split; [symmetry; apply firstn_skipn|]. split; [apply firstn_length_le; exact H|apply length_skipn].
  Qed.

  Lemma report_msg_ok : program_logic_goal_for_function! report_msg.
  Proof.
    repeat straightline.
    assert (Hd : Zmod.unsigned dlen = Z.of_nat (List.length dm)) by assumption.
    assert (Hn : Zmod.unsigned nlen = Z.of_nat (List.length nc)) by assumption.
    assert (Ho : Zmod.unsigned olen = Z.of_nat (List.length ot)) by assumption.
    assert (Hh : List.length hs = 64%nat) by assumption.
    assert (Hol : List.length old = (96 + List.length dm + List.length nc + List.length ot)%nat) by assumption.
    assert (Hfit : Z.of_nat (List.length old) < 2 ^ 32) by assumption.
    assert (Ed : dlen = bits.of_Z 32 (Z.of_nat (List.length dm))) by (rewrite <-(Zmod.of_Z_unsigned dlen), Hd; reflexivity).
    assert (En : nlen = bits.of_Z 32 (Z.of_nat (List.length nc))) by (rewrite <-(Zmod.of_Z_unsigned nlen), Hn; reflexivity).
    destruct (take_split 8 old) as (a1 & t1 & E1 & L1 & R1); [lia|].
    destruct (take_split (List.length dm) t1) as (a2 & t2 & E2 & L2 & R2); [lia|].
    destruct (take_split 8 t2) as (a3 & t3 & E3 & L3 & R3); [lia|].
    destruct (take_split 8 t3) as (a4 & t4 & E4 & L4 & R4); [lia|].
    destruct (take_split (List.length nc) t4) as (a5 & t5 & E5 & L5 & R5); [lia|].
    destruct (take_split 64 t5) as (a6 & t6 & E6 & L6 & R6); [lia|].
    destruct (take_split 8 t6) as (a7 & a8 & E7 & L7 & L8); [lia|].
    assert (L8' : List.length a8 = List.length ot) by lia.
    set (p1 := Zmod.add p (bits.of_Z 32 8)). set (p2 := Zmod.add p1 dlen).
    set (q := Zmod.add p2 (bits.of_Z 32 8)). set (p3 := Zmod.add p2 (bits.of_Z 32 16)).
    set (p4 := Zmod.add p3 nlen). set (r := Zmod.add p4 (bits.of_Z 32 64)). set (r8 := Zmod.add p4 (bits.of_Z 32 72)).
    assert (LY : forall b1 b2 b3 b4 b5 b6 b7 b8 : list Init.Byte.byte,
      List.length b1 = 8%nat -> List.length b2 = List.length dm -> List.length b3 = 8%nat -> List.length b4 = 8%nat ->
      List.length b5 = List.length nc -> List.length b6 = 64%nat -> List.length b7 = 8%nat ->
      Lift1Prop.iff1 (arr p (b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8))
        (sep (arr p b1) (sep (arr p1 b2) (sep (arr p2 b3) (sep (arr q b4) (sep (arr p3 b5) (sep (arr p4 b6)
          (sep (arr r b7) (arr r8 b8))))))))).
    { intros. apply (msg_layout p p1 p2 q p3 p4 r r8 (List.length dm) (List.length nc));
        try assumption; try reflexivity; [unfold p2; rewrite <- Ed|unfold p4; rewrite <- En]; reflexivity. }
    match goal with Hm : context [array ptsto _ p old] |- _ =>
      rewrite E1, E2, E3, E4, E5, E6, E7 in Hm; seprewrite_in (LY a1 a2 a3 a4 a5 a6 a7 a8 L1 L2 L3 L4 L5 L6 L7) Hm end.
    assert (H64 : Zmod.unsigned (bits.of_Z 32 64) = Z.of_nat 64) by (apply bits.unsigned_of_Z_small; lia).
    repeat straightline.
    (* longueur du domaine *)
    straightline_call.
    { refine (conj _ (conj L1 Hd)). unfold p1, p2, q, p3, p4, r, r8 in *. subs. ecancel_assumption. }
    after_call.
    straightline_call.
    { refine (conj _ (conj L2 Hd)). unfold p1, p2, q, p3, p4, r, r8 in *. subs. ecancel_assumption. }
    after_call.
    straightline_call.
    { refine (conj _ (conj L3 Hn)). unfold p1, p2, q, p3, p4, r, r8 in *. subs. ecancel_assumption. }
    after_call.
    straightline_call.
    { refine (conj _ (conj L4 H64)). unfold p1, p2, q, p3, p4, r, r8 in *. subs. ecancel_assumption. }
    after_call.
    straightline_call.
    { refine (conj _ (conj L5 Hn)). unfold p1, p2, q, p3, p4, r, r8 in *. subs. ecancel_assumption. }
    after_call.
    straightline_call.
    { refine (conj _ (conj (eq_trans L6 (eq_sym Hh)) _)). 2: { rewrite Hh. exact H64. }
      unfold p1, p2, q, p3, p4, r, r8 in *. subs. ecancel_assumption. }
    after_call.
    straightline_call.
    { refine (conj _ (conj L7 Ho)). unfold p1, p2, q, p3, p4, r, r8 in *. subs. ecancel_assumption. }
    after_call.
    straightline_call.
    { refine (conj _ (conj L8' Ho)). unfold p1, p2, q, p3, p4, r, r8 in *. subs. ecancel_assumption. }
    after_call.
    split. { trace_vars. subst. close_trace. }
    assert (Em : EN.message dm nc hs ot =
      EN.len8 (List.length dm) ++ dm ++ EN.len8 (List.length nc) ++ EN.len8 64 ++ nc ++ hs ++ EN.len8 (List.length ot) ++ ot).
    { unfold EN.message, EN.header. rewrite Hh, <- !app_assoc. reflexivity. }
    rewrite Em.
    coqutil.Map.SeparationLogic.seprewrite
      (LY (EN.len8 (List.length dm)) dm (EN.len8 (List.length nc)) (EN.len8 64) nc hs (EN.len8 (List.length ot)) ot
         (EN.len8_length _) eq_refl (EN.len8_length _) (EN.len8_length _) eq_refl Hh (EN.len8_length _)).
    unfold p1, p2, q, p3, p4, r, r8 in *. subs. ecancel_assumption.
  Qed.

  (** Le descripteur : neuf mots de 32 bits. *)
  Lemma desc_layout (d w0 w1 w2 w3 w4 w5 w6 w7 w8 : word) :
    Lift1Prop.iff1 (array scalar (bits.of_Z 32 4) d [w0; w1; w2; w3; w4; w5; w6; w7; w8])
      (sep (scalar32 d w0) (sep (scalar32 (Zmod.add d (bits.of_Z 32 4)) w1) (sep (scalar32 (Zmod.add d (bits.of_Z 32 8)) w2)
       (sep (scalar32 (Zmod.add d (bits.of_Z 32 12)) w3) (sep (scalar32 (Zmod.add d (bits.of_Z 32 16)) w4)
       (sep (scalar32 (Zmod.add d (bits.of_Z 32 20)) w5) (sep (scalar32 (Zmod.add d (bits.of_Z 32 24)) w6)
       (sep (scalar32 (Zmod.add d (bits.of_Z 32 28)) w7) (sep (scalar32 (Zmod.add d (bits.of_Z 32 32)) w8) (emp True)))))))))).
  Proof. cbn [array]. rewrite !addr_add. cbn [Z.add Pos.add Pos.succ Pos.add_carry]. reflexivity. Qed.

  Global Instance spec_of_attest_report : spec_of "attest_report" :=
    fnspec! "attest_report" d buf ob out kp ws /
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
        exists pre' obuf' tag work',
          M =* array scalar (bits.of_Z 32 4) d [key; klen; adom; dlen; an; nlen; ah; ao; olen] *
            arr key kb * arr adom dm * arr an nc * arr ah hs * arr ao ot *
            arr buf (pre' ++ EN.message dm nc hs ot) * arr ob obuf' * arr out tag * parr kp ks * arr ws work' * R /\
          List.length pre' = 128%nat /\ List.length obuf' = 192%nat /\ List.length tag = 64%nat /\
          List.length work' = 1024%nat /\
          Zmod.unsigned len = Z.of_nat (List.length (EN.message dm nc hs ot)) /\
          tag = EN.HMAC kb (EN.message dm nc hs ot) }.

  Lemma report_ok : program_logic_goal_for_function! attest_report.
  Proof.
    repeat straightline.
    assert (Hkl : Zmod.unsigned klen = Z.of_nat (List.length kb)) by assumption.
    assert (Hd : Zmod.unsigned dlen = Z.of_nat (List.length dm)) by assumption.
    assert (Hn : Zmod.unsigned nlen = Z.of_nat (List.length nc)) by assumption.
    assert (Ho : Zmod.unsigned olen = Z.of_nat (List.length ot)) by assumption.
    assert (Hk : (List.length kb <= 128)%nat) by assumption.
    assert (Hh : List.length hs = 64%nat) by assumption.
    assert (Hpre : List.length pre = 128%nat) by assumption.
    assert (Hol : List.length old = (96 + List.length dm + List.length nc + List.length ot)%nat) by assumption.
    assert (Hfit : 128 + Z.of_nat (List.length old) < 2 ^ 32) by assumption.
    assert (Hob : List.length obuf = 192%nat) by assumption.
    assert (Ho0 : List.length o0 = 64%nat) by assumption.
    assert (Hw : List.length work = 1024%nat) by assumption.
    assert (Hks : List.length ks = 80%nat) by assumption.
    assert (HK : vals ks = AizelinSB.Sha512.K) by assumption.
    match goal with Hm : context [array scalar] |- _ => seprewrite_in (desc_layout d key klen adom dlen an nlen ah ao olen) Hm end.
    match goal with Hm : context [array ptsto _ buf (pre ++ old)] |- _ =>
      seprewrite_in (cut2 buf (Zmod.add buf (bits.of_Z 32 128)) pre old ltac:(rewrite Hpre; reflexivity)) Hm end.
    repeat straightline.
    straightline_call.
    { refine (conj _ (conj Hd (conj Hn (conj Ho (conj Hh (conj Hol _)))))). 2: lia. ecancel_assumption. }
    intros (-> & -> & (k1 & Hk1) & Hm1).
    repeat straightline.
    set (msg := EN.message dm nc hs ot) in *.
    assert (Lm : List.length msg = List.length old) by (subst msg; rewrite message_length, Hol by exact Hh; reflexivity).
    seprewrite_in (iff1_sym (cut2 buf (Zmod.add buf (bits.of_Z 32 128)) pre msg ltac:(rewrite Hpre; reflexivity))) Hm1.
    assert (L96 : Zmod.unsigned (dlen + nlen + olen + bits.of_Z 32 96)%Zmod = Z.of_nat (List.length msg)).
    { rewrite !Zmod.unsigned_add, Hd, Hn, Ho, bits.unsigned_of_Z_small by lia.
      assert (LS : Z.of_nat (List.length msg) = Z.of_nat (List.length dm) + Z.of_nat (List.length nc) + Z.of_nat (List.length ot) + 96) by (rewrite Lm, Hol; lia).
      assert (LB : Z.of_nat (List.length msg) < 2 ^ 32) by (rewrite Lm; lia).
      rewrite Z.add_mod_idemp_l by lia. rewrite <- Z.add_assoc. rewrite Z.add_mod_idemp_l by lia. rewrite Z.mod_small by lia. lia. }
    straightline_call.
    { refine (conj _ (conj Hkl (conj Hk (conj Hpre (conj L96 (conj _ (conj Hob (conj Ho0 (conj Hw (conj Hks HK)))))))))).
      2: lia. ecancel_assumption. }
    intros (-> & -> & (k2 & Hk2) & pre' & obuf' & o' & work' & Hm2 & Lp & Lob' & Lo' & Lw' & Hv).
    repeat straightline.
    split. { trace_vars. subst. close_trace. }
    exists pre', obuf', o', work'.
    split; [|split; [exact Lp|split; [exact Lob'|split; [exact Lo'|split; [exact Lw'|split; [exact L96|]]]]]].
    - coqutil.Map.SeparationLogic.seprewrite (desc_layout d key klen adom dlen an nlen ah ao olen).
      ecancel_assumption.
    - unfold EN.HMAC. change (map EN.zb kb) with (mz kb). change (map EN.zb msg) with (mz msg).
      rewrite <- Hv. symmetry. exact (map_bz_unsigned o').
  Qed.
End WithParameters.

Print Assumptions put_len8_ok.
Print Assumptions copy_byte_ok.
Print Assumptions copy_bytes_ok.
Print Assumptions report_msg_ok.
Print Assumptions report_ok.
