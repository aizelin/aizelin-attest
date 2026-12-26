(** Correction de [hmac_sha512] (HmacCode.v) contre [Attest.Hmac.hmac_sha512] (proofs/Hmac.v). *)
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
From Attest Require Sha512 Hmac.
From AizelinHmac Require Import HmacCode.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

(** Les deux copies de la spécification de SHA-512 sont la même fonction. La preuve va définition par définition : une
    conversion directe de [sha512] évalue les constantes et ne termine pas. *)
Module SB := AizelinSB.Sha512.
Module AT := Attest.Sha512.

Lemma H0_same : SB.H0 = AT.H0.
Proof. vm_compute. reflexivity. Qed.
Lemma K_same : SB.K = AT.K.
Proof. vm_compute. reflexivity. Qed.
(* Fonctions à argument variable : la conversion est immédiate. *)
Lemma words_same bs f : SB.words bs f = AT.words bs f.
Proof. reflexivity. Qed.
Lemma schedule_same ws n : SB.schedule ws n = AT.schedule ws n.
Proof. reflexivity. Qed.
Lemma rounds_same s ks ws : SB.rounds s ks ws = AT.rounds s ks ws.
Proof. reflexivity. Qed.
Lemma of_list_same l : SB.of_list l = AT.of_list l.
Proof. reflexivity. Qed.
Lemma to_list_same s : SB.to_list s = AT.to_list s.
Proof. reflexivity. Qed.
Lemma addw_same x y : SB.addw x y = AT.addw x y.
Proof. reflexivity. Qed.
Lemma take_same n l : SB.take n l = AT.take n l.
Proof. reflexivity. Qed.
Lemma drop_same n l : SB.drop n l = AT.drop n l.
Proof. reflexivity. Qed.
Lemma be_bytes_same x n : SB.be_bytes x n = AT.be_bytes x n.
Proof. reflexivity. Qed.
Lemma pad_same m : SB.pad m = AT.pad m.
Proof. reflexivity. Qed.

Lemma compress_same h b : SB.compress h b = AT.compress h b.
Proof.
  unfold SB.compress, AT.compress. cbv zeta.
  rewrite words_same, schedule_same, K_same, of_list_same, rounds_same, to_list_same.
  apply map_ext. intros p. apply addw_same.
Qed.
Lemma blocks_fold_same f : forall h bs, SB.blocks_fold h bs f = AT.blocks_fold h bs f.
Proof.
  induction f as [|f IH]; intros h bs; cbn [SB.blocks_fold AT.blocks_fold]; [reflexivity|].
  destruct bs; [reflexivity|]. rewrite IH, compress_same, take_same, drop_same. reflexivity.
Qed.
Lemma sha512_same (m : list Z) : SB.sha512 m = AT.sha512 m.
Proof.
  unfold SB.sha512, AT.sha512. cbv zeta. rewrite pad_same, H0_same, blocks_fold_same.
  apply flat_map_ext. intros w. apply be_bytes_same.
Qed.

Lemma sha512_hmac k m :
  SB.sha512 (Hmac.xor_pad 0x5c (Hmac.key_block k) ++ SB.sha512 (Hmac.xor_pad 0x36 (Hmac.key_block k) ++ m)) = Hmac.hmac_sha512 k m.
Proof.
  unfold Hmac.hmac_sha512. cbv zeta.
  generalize (Hmac.xor_pad 0x5c (Hmac.key_block k)) (Hmac.xor_pad 0x36 (Hmac.key_block k)). intros opad ipad.
  rewrite (sha512_same (ipad ++ m)). apply sha512_same.
Qed.

(** La clé complétée à un bloc, xor [c]. *)
Definition xpad (c : Z) (kb : list Init.Byte.byte) : list Init.Byte.byte :=
  List.map (fun b => byte.of_Z (Z.lxor (byte.unsigned b) c)) (kb ++ repeat Byte.x00 (128 - List.length kb)).

Lemma xpad_length c kb : (List.length kb <= 128)%nat -> List.length (xpad c kb) = 128%nat.
Proof. intros. unfold xpad. rewrite length_map, length_app, repeat_length. lia. Qed.

Lemma lxor_octet u c : 0 <= u < 256 -> 0 <= c < 256 -> Z.lxor u c mod 256 = Z.lxor c u.
Proof.
  intros Hu Hc. change 256 with (2 ^ 8) in *. apply Z.bits_inj'. intros n Hn.
  destruct (Z.ltb_spec n 8).
  - rewrite Z.mod_pow2_bits_low by lia. rewrite !Z.lxor_spec. apply Bool.xorb_comm.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite Z.lxor_spec.
    rewrite <-(Z.mod_small c (2 ^ 8)), <-(Z.mod_small u (2 ^ 8)) by assumption.
    rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

(** [xpad] est le bourrage de la spécification. *)
Lemma xpad_spec c kb : 0 <= c < 256 -> (List.length kb <= 128)%nat ->
  mz (xpad c kb) = Hmac.xor_pad c (Hmac.key_block (mz kb)).
Proof.
  intros Hc Hk. unfold Hmac.xor_pad, Hmac.key_block, Hmac.block.
  assert (Hl : List.length (mz kb) = List.length kb) by apply length_map.
  destruct (Nat.ltb_spec 128 (List.length (mz kb))); [lia|].
  rewrite Hl. unfold xpad, mz.
  assert (Hz : repeat 0 (128 - List.length kb) = List.map byte.unsigned (repeat Byte.x00 (128 - List.length kb)))
    by (rewrite map_repeat; reflexivity).
  rewrite Hz, <-map_app, !map_map. apply map_ext. intros b.
  rewrite byte.unsigned_of_Z. unfold byte.wrap. apply lxor_octet; [apply byte.unsigned_range|exact Hc].
Qed.

Lemma xpad_nth c kb (j : nat) : (List.length kb <= 128)%nat -> (j < 128)%nat ->
  nth j (xpad c kb) dbyte = byte.of_Z (Z.lxor (byte.unsigned (nth j kb Byte.x00)) c).
Proof.
  intros Hk Hj. unfold xpad.
  rewrite (nth_indep _ dbyte ((fun b => byte.of_Z (Z.lxor (byte.unsigned b) c)) Byte.x00))
    by (rewrite length_map, length_app, repeat_length; lia).
  rewrite (map_nth (fun b => byte.of_Z (Z.lxor (byte.unsigned b) c))). do 3 f_equal.
  destruct (Nat.ltb_spec j (List.length kb)).
  - apply app_nth1; assumption.
  - rewrite app_nth2 by assumption. rewrite nth_repeat. symmetry. apply nth_overflow. assumption.
Qed.

(** La zone de travail, découpée selon ses usages. *)
Lemma ws_split (w : list Init.Byte.byte) : List.length w = 1024%nat ->
  exists wsl ssl hsl tbl, w = of_pairs wsl ++ (of_pairs ssl ++ (of_pairs hsl ++ tbl)) /\
    List.length wsl = 80%nat /\ List.length ssl = 8%nat /\ List.length hsl = 8%nat /\ List.length tbl = 256%nat.
Proof.
  intros H.
  assert (T : forall n (l : list Init.Byte.byte), (n <= List.length l)%nat -> exists a b, l = a ++ b /\ List.length a = n).
  { intros n l Hn. exists (firstn n l), (skipn n l). split; [symmetry; apply firstn_skipn|apply firstn_length_le; exact Hn]. }
  destruct (T 640%nat w) as (w1 & r1 & -> & L1); [lia|]. rewrite length_app in H.
  destruct (T 64%nat r1) as (w2 & r2 & -> & L2); [lia|]. rewrite length_app in H.
  destruct (T 64%nat r2) as (w3 & r3 & -> & L3); [lia|]. rewrite length_app in H.
  destruct (pairs_exist 80 w1 L1) as (wsl & Lw & E1).
  destruct (pairs_exist 8 w2 L2) as (ssl & Ls & E2).
  destruct (pairs_exist 8 w3 L3) as (hsl & Lh & E3).
  exists wsl, ssl, hsl, r3. rewrite E1, E2, E3. repeat split; try assumption. lia.
Qed.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.
  Local Notation arr := (array ptsto (bits.of_Z 32 1)).

  Lemma ws_layout (a : word) (wsl ssl hsl : list (word * word)) (tbl : list Init.Byte.byte) :
    List.length wsl = 80%nat -> List.length ssl = 8%nat -> List.length hsl = 8%nat ->
    Lift1Prop.iff1 (arr a (of_pairs wsl ++ (of_pairs ssl ++ (of_pairs hsl ++ tbl))))
      (sep (parr a wsl) (sep (parr (Zmod.add a (bits.of_Z 32 640)) ssl) (sep (parr (Zmod.add a (bits.of_Z 32 704)) hsl)
           (arr (Zmod.add a (bits.of_Z 32 768)) tbl)))).
  Proof.
    intros H1 H2 H3.
    rewrite !array_append. rewrite !of_pairs_length, H1, H2, H3.
    rewrite unit_size, !Z.mul_1_l, !addr_add.
    change (Z.of_nat (8 * 80) + Z.of_nat (8 * 8) + Z.of_nat (8 * 8)) with 768.
    change (Z.of_nat (8 * 80) + Z.of_nat (8 * 8)) with 704.
    change (Z.of_nat (8 * 80)) with 640.
    rewrite !bytes_parr. cancel.
  Qed.

  Global Instance spec_of_xpad_step : spec_of "xpad_step" :=
    fnspec! "xpad_step" dst key klen t x / (d kb : list Init.Byte.byte) (j : nat) R,
    { requires k tr m := m =* arr dst d * arr key kb * R /\
        (j < List.length d)%nat /\ Zmod.unsigned t = Z.of_nat j /\ Zmod.unsigned klen = Z.of_nat (List.length kb) /\
        Zmod.unsigned x < 256;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        M =* arr dst (setnth j (byte.of_Z (Z.lxor (byte.unsigned (nth j kb Byte.x00)) (Zmod.unsigned x))) d) * arr key kb * R }.

  Lemma xpad_step_ok : program_logic_goal_for_function! xpad_step.
  Proof.
    repeat straightline.
    assert (Ht : Zmod.unsigned t = Z.of_nat j) by assumption.
    assert (Hkl : Zmod.unsigned klen = Z.of_nat (List.length kb)) by assumption.
    assert (Et : t = bits.of_Z 32 (Z.of_nat j)) by (rewrite <-(Zmod.of_Z_unsigned t), Ht; reflexivity).
    pose proof (uns_range x) as Hc.
    assert (Hx : forall b : Init.Byte.byte,
      byte.of_Z (Zmod.unsigned (Zmod.xor (bits.of_Z 32 (byte.unsigned b)) x)) = byte.of_Z (Z.lxor (byte.unsigned b) (Zmod.unsigned x))).
    { intros b. pose proof (byte.unsigned_range b).
      rewrite bits.unsigned_xor, bits.unsigned_of_Z_small by lia. reflexivity. }
    hnf. eexists. eexists. split; [repeat straightline|].
    split; intros Hv.
    - rewrite Ht, Hkl in Hv.
      destruct (Z.ltb_spec (Z.of_nat j) (Z.of_nat (List.length kb))) as [Hj|Hj]; [|exfalso; apply Hv; cbn; apply Zmod.unsigned_0].
      assert (Hjk : (j < List.length kb)%nat) by lia.
      subst t.
      seprewrite_in (bget key kb j Hjk) H.
      seprewrite_in (bget dst d j ltac:(lia)) H.
      repeat straightline.
      split. { close_trace. }
      repeat match goal with x := _ : bits 32 |- _ => subst x end.
      rewrite (nth_indep kb Byte.x00 dbyte) by lia. rewrite ?Hx in *.
      coqutil.Map.SeparationLogic.seprewrite (bset dst d j (byte.of_Z (Z.lxor (byte.unsigned (nth j kb dbyte)) (Zmod.unsigned x))) ltac:(lia)).
      coqutil.Map.SeparationLogic.seprewrite (bget key kb j Hjk).
      ecancel_assumption.
    - rewrite Ht, Hkl in Hv.
      revert Hv. destruct (Z.ltb_spec (Z.of_nat j) (Z.of_nat (List.length kb))) as [Hj|Hj]; intros Hv.
      { exfalso. vm_compute in Hv. discriminate Hv. }
      subst t.
      seprewrite_in (bget dst d j ltac:(lia)) H.
      repeat straightline.
      split. { close_trace. }
      repeat match goal with x := _ : bits 32 |- _ => subst x end.
      rewrite (nth_overflow kb Byte.x00) by lia.
      assert (Hnul : byte.of_Z (Zmod.unsigned (Zmod.xor (bits.of_Z 32 0) x)) = byte.of_Z (Z.lxor (byte.unsigned Byte.x00) (Zmod.unsigned x))).
      { rewrite bits.unsigned_xor, bits.unsigned_of_Z_small by lia. reflexivity. }
      rewrite ?Hnul in *.
      coqutil.Map.SeparationLogic.seprewrite (bset dst d j (byte.of_Z (Z.lxor (byte.unsigned Byte.x00) (Zmod.unsigned x))) ltac:(lia)).
      ecancel_assumption.
  Qed.

  Local Existing Instance Sha512Main.spec_of_sha512_len.

  Global Instance spec_of_hmac_sha512 : spec_of "hmac_sha512" :=
    fnspec! "hmac_sha512" key klen buf len ob out kp ws /
        (kb pre msg obuf o work : list Init.Byte.byte) (ks : list (word * word)) R,
    { requires k tr m := m =* arr key kb * arr buf (pre ++ msg) * arr ob obuf * arr out o * parr kp ks * arr ws work * R /\
        Zmod.unsigned klen = Z.of_nat (List.length kb) /\ (List.length kb <= 128)%nat /\
        List.length pre = 128%nat /\ Zmod.unsigned len = Z.of_nat (List.length msg) /\
        128 + Z.of_nat (List.length msg) < 2 ^ 32 /\ List.length obuf = 192%nat /\ List.length o = 64%nat /\
        List.length work = 1024%nat /\ List.length ks = 80%nat /\ vals ks = AizelinSB.Sha512.K;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        exists pre' obuf' o' work',
          M =* arr key kb * arr buf (pre' ++ msg) * arr ob obuf' * arr out o' * parr kp ks * arr ws work' * R /\
          List.length pre' = 128%nat /\ List.length obuf' = 192%nat /\ List.length o' = 64%nat /\
          List.length work' = 1024%nat /\ mz o' = Hmac.hmac_sha512 (mz kb) (mz msg) }.

  Lemma hmac_ok : program_logic_goal_for_function! hmac_sha512.
  Proof.
    repeat straightline.
    assert (Hkl : Zmod.unsigned klen = Z.of_nat (List.length kb)) by assumption.
    assert (Hk : (List.length kb <= 128)%nat) by assumption.
    assert (Hpre : List.length pre = 128%nat) by assumption.
    assert (Hlen : Zmod.unsigned len = Z.of_nat (List.length msg)) by assumption.
    assert (Hfit : 128 + Z.of_nat (List.length msg) < 2 ^ 32) by assumption.
    assert (Hob : List.length obuf = 192%nat) by assumption.
    assert (Ho : List.length o = 64%nat) by assumption.
    assert (Hks : List.length ks = 80%nat) by assumption.
    assert (HK : vals ks = AizelinSB.Sha512.K) by assumption.
    destruct (ws_split work ltac:(assumption)) as (wsl & ssl & hsl & tbl & Ew & L1 & L2 & L3 & L4).
    match goal with Hm : context [array ptsto _ ws work] |- _ =>
      rewrite Ew in Hm; seprewrite_in (ws_layout ws wsl ssl hsl tbl L1 L2 L3) Hm end.
    match goal with Hm : context [array ptsto _ buf (pre ++ msg)] |- _ =>
      seprewrite_in (array_append ptsto (bits.of_Z 32 1) pre msg buf) Hm;
      rewrite unit_size, Z.mul_1_l, Hpre in Hm; change (Z.of_nat 128) with 128 in Hm end.
    destruct (take_split 128 obuf) as (ob1 & ob2 & Eob & Lob1); [lia|].
    assert (Lob2 : List.length ob2 = 64%nat) by (rewrite Eob, length_app in Hob; lia).
    match goal with Hm : context [array ptsto _ ob obuf] |- _ =>
      rewrite Eob in Hm; seprewrite_in (array_append ptsto (bits.of_Z 32 1) ob1 ob2 ob) Hm;
      rewrite unit_size, Z.mul_1_l, Lob1 in Hm; change (Z.of_nat 128) with 128 in Hm end.
    (* bloc interne : K0 xor ipad *)
    set (ipad := xpad 0x36 kb).
    assert (Li : List.length ipad = 128%nat) by (apply xpad_length; exact Hk).
    eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
      refine (while_counter functions _ _ 128
        (fun j m' => (arr buf (firstn j ipad ++ skipn j pre) * (arr key kb * (arr (Zmod.add buf (bits.of_Z 32 128)) msg *
           (arr ob ob1 * (arr (Zmod.add ob (bits.of_Z 32 128)) ob2 * (arr out o * (parr kp ks * (parr ws wsl *
           (parr (Zmod.add ws (bits.of_Z 32 640)) ssl * (parr (Zmod.add ws (bits.of_Z 32 704)) hsl *
           (arr (Zmod.add ws (bits.of_Z 32 768)) tbl * R)))))))))))%sep m')
        ltac:(cbn; lia) ?[Hstep1] _ _ _ 0%nat ltac:(lia) ?[Hinit1])].
    3: { cbn [firstn skipn app]. ecancel_assumption. }
    2: { intros j mA kA trA Hj Hm.
      assert (Lc : List.length (firstn j ipad ++ skipn j pre) = 128%nat)
        by (rewrite length_app, length_firstn, length_skipn; lia).
      assert (Hc : Zmod.unsigned (bits.of_Z 32 0x36) = 0x36) by (apply bits.unsigned_of_Z_small; lia).
      repeat straightline.
      straightline_call.
      { refine (conj _ (conj _ (conj _ (conj _ _)))).
        - ecancel_assumption.
        - instantiate (1 := j). lia.
        - apply bits.unsigned_of_Z_small. lia.
        - exact Hkl.
        - rewrite Hc. lia. }
      intros (-> & -> & (k1 & Hk1) & Hm1).
      repeat straightline.
      split. { trace_vars. close_trace. }
      split; [reflexivity|].
      split.
      { repeat match goal with x := map.put _ "t" _ |- _ => subst x end.
        repeat match goal with x := (_ + _)%Zmod |- _ => subst x end.
        rewrite map.put_put_same. rewrite of_nat_S. reflexivity. }
      rewrite Hc in Hm1. rewrite <-(xpad_nth 0x36 kb j Hk Hj) in Hm1. fold ipad in Hm1.
      rewrite setnth_prefix in Hm1 by lia. ecancel_assumption. }
    cbv [Morphisms.pointwise_relation Basics.impl].
    intros kq tq mq lq ((kx & Hkx) & -> & -> & Hm).
    rewrite firstn_all2 in Hm by lia. rewrite skipn_all2 in Hm by lia. rewrite app_nil_r in Hm.
    repeat straightline.
    (* hachage interne *)
    assert (Lim : List.length (ipad ++ msg) = (128 + List.length msg)%nat) by (rewrite length_app, Li; reflexivity).
    straightline_call.
    { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
      - match goal with |- context [array ptsto _ buf ?B] => unify B (ipad ++ msg) end.
        coqutil.Map.SeparationLogic.seprewrite (array_append ptsto (bits.of_Z 32 1) ipad msg buf).
        rewrite unit_size, Z.mul_1_l, Li. change (Z.of_nat 128) with 128.
        ecancel_assumption.
      - rewrite Lim, Zmod.unsigned_add, Hlen, bits.unsigned_of_Z_small by lia. rewrite Z.mod_small by lia. lia.
      - exact Lob2.
      - exact L1.
      - exact L2.
      - exact Hks.
      - exact L3.
      - exact L4.
      - exact HK. }
    intros (-> & -> & (k2 & Hk2) & inner & ws1 & ss1 & hs1 & tb1 & Hm1 & Hv1 & Lin & Lws1 & Lss1 & Lhs1 & Ltb1).
    repeat straightline.
    seprewrite_in (array_append ptsto (bits.of_Z 32 1) ipad msg buf) Hm1.
    rewrite unit_size, Z.mul_1_l, Li in Hm1. change (Z.of_nat 128) with 128 in Hm1.
    (* bloc externe : K0 xor opad *)
    set (opad := xpad 0x5c kb).
    assert (Lo : List.length opad = 128%nat) by (apply xpad_length; exact Hk).
    eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
      refine (while_counter functions _ _ 128
        (fun j m' => (arr ob (firstn j opad ++ skipn j ob1) * (arr key kb * (arr buf ipad *
           (arr (Zmod.add buf (bits.of_Z 32 128)) msg * (arr (Zmod.add ob (bits.of_Z 32 128)) inner * (arr out o *
           (parr kp ks * (parr ws ws1 * (parr (Zmod.add ws (bits.of_Z 32 640)) ss1 *
           (parr (Zmod.add ws (bits.of_Z 32 704)) hs1 * (arr (Zmod.add ws (bits.of_Z 32 768)) tb1 * R)))))))))))%sep m')
        ltac:(cbn; lia) ?[Hstep2] _ _ _ 0%nat ltac:(lia) ?[Hinit2])].
    3: { cbn [firstn skipn app]. ecancel_assumption. }
    2: { intros j mA kA trA Hj Hm2.
      assert (Lc : List.length (firstn j opad ++ skipn j ob1) = 128%nat)
        by (rewrite length_app, length_firstn, length_skipn; lia).
      assert (Hc : Zmod.unsigned (bits.of_Z 32 0x5c) = 0x5c) by (apply bits.unsigned_of_Z_small; lia).
      repeat straightline.
      straightline_call.
      { refine (conj _ (conj _ (conj _ (conj _ _)))).
        - ecancel_assumption.
        - instantiate (1 := j). lia.
        - apply bits.unsigned_of_Z_small. lia.
        - exact Hkl.
        - rewrite Hc. lia. }
      intros (-> & -> & (k3 & Hk3) & Hm3).
      repeat straightline.
      split. { trace_vars. close_trace. }
      split; [reflexivity|].
      split.
      { repeat match goal with x := map.put _ "t" _ |- _ => subst x end.
        repeat match goal with x := (_ + _)%Zmod |- _ => subst x end.
        rewrite map.put_put_same. rewrite of_nat_S. reflexivity. }
      rewrite Hc in Hm3. rewrite <-(xpad_nth 0x5c kb j Hk Hj) in Hm3. fold opad in Hm3.
      rewrite setnth_prefix in Hm3 by lia. ecancel_assumption. }
    cbv [Morphisms.pointwise_relation Basics.impl].
    intros kq2 tq2 mq2 lq2 ((kx2 & Hkx2) & -> & -> & Hm2).
    rewrite firstn_all2 in Hm2 by lia. rewrite skipn_all2 in Hm2 by lia. rewrite app_nil_r in Hm2.
    repeat straightline.
    (* hachage externe *)
    assert (Loi : List.length (opad ++ inner) = 192%nat) by (rewrite length_app, Lo, Lin; reflexivity).
    straightline_call.
    { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
      - match goal with |- context [array ptsto _ ob ?B] => unify B (opad ++ inner) end.
        coqutil.Map.SeparationLogic.seprewrite (array_append ptsto (bits.of_Z 32 1) opad inner ob).
        rewrite unit_size, Z.mul_1_l, Lo. change (Z.of_nat 128) with 128.
        ecancel_assumption.
      - rewrite Loi. apply bits.unsigned_of_Z_small. lia.
      - exact Ho.
      - exact Lws1.
      - exact Lss1.
      - exact Hks.
      - exact Lhs1.
      - exact Ltb1.
      - exact HK. }
    intros (-> & -> & (k4 & Hk4) & o2 & ws2 & ss2 & hs2 & tb2 & Hm3 & Hv2 & Lo2 & Lws2 & Lss2 & Lhs2 & Ltb2).
    repeat straightline.
    split. { trace_vars. subst. close_trace. }
    exists ipad, (opad ++ inner), o2, (of_pairs ws2 ++ (of_pairs ss2 ++ (of_pairs hs2 ++ tb2))).
    split; [|split; [exact Li|split; [exact Loi|split; [exact Lo2|split]]]].
    - coqutil.Map.SeparationLogic.seprewrite (ws_layout ws ws2 ss2 hs2 tb2 Lws2 Lss2 Lhs2).
      coqutil.Map.SeparationLogic.seprewrite (array_append ptsto (bits.of_Z 32 1) ipad msg buf).
      rewrite unit_size, Z.mul_1_l, Li. change (Z.of_nat 128) with 128.
      ecancel_assumption.
    - rewrite !length_app, !of_pairs_length, Lws2, Lss2, Lhs2, Ltb2. reflexivity.
    - rewrite Hv2. unfold mz at 1. rewrite map_app. fold (mz opad) (mz inner). rewrite Hv1. unfold mz at 2. rewrite map_app.
      fold (mz ipad) (mz msg). unfold ipad, opad. rewrite !xpad_spec by (try exact Hk; lia). exact (sha512_hmac (mz kb) (mz msg)).
  Qed.
End WithParameters.

Print Assumptions xpad_step_ok.
Print Assumptions hmac_ok.
