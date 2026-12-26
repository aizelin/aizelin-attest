(** Rapport d'attestation en bedrock2, pour RV32IM : assemblage du message d'[Encodage.v], puis tag par [hmac_sha512]. *)
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

(** [v] sur 8 octets, gros-boutiste. *)
Definition put_len8 := func! (p, v) {
  store1(p, $0); store1(p + $1, $0); store1(p + $2, $0); store1(p + $3, $0);
  put_be32(p + $4, v)
}.

Definition copy_byte := func! (dst, src, t) { store1(dst + t, load1(src + t)) }.

Definition copy_bytes := func! (dst, src, n) {
  t = $0;
  while t < n { copy_byte(dst, src, t); t = t + $1 }
}.

(** [p] : 96 + dlen + nlen + olen octets, reçoit [message dom n h o] ; [h] : empreinte de 64 octets.
    Huit arguments au plus par fonction : limite du compilateur de bedrock2. *)
Definition report_msg := func! (p, dom, dlen, n, nlen, h, o, olen) {
  put_len8(p, dlen);
  p = p + $8;
  copy_bytes(p, dom, dlen);
  p = p + dlen;
  put_len8(p, nlen);
  put_len8(p + $8, $64);
  p = p + $16;
  copy_bytes(p, n, nlen);
  p = p + nlen;
  copy_bytes(p, h, $64);
  put_len8(p + $64, olen);
  copy_bytes(p + $72, o, olen)
}.

(** [d] : descripteur, neuf mots key, klen, dom, dlen, n, nlen, h, o, olen (lus seulement).
    [buf] : 128 octets libres puis la place du message ; [ob], [out], [kp], [ws] : comme [hmac_sha512].
    Rend la longueur du message. *)
Definition attest_report := func! (d, buf, ob, out, kp, ws) ~> len {
  report_msg(buf + $128, load4(d + $8), load4(d + $12), load4(d + $16), load4(d + $20), load4(d + $24),
             load4(d + $28), load4(d + $32));
  len = load4(d + $12) + load4(d + $20) + load4(d + $32) + $96;
  hmac_sha512(load4(d), load4(d + $4), buf, len, ob, out, kp, ws)
}.
