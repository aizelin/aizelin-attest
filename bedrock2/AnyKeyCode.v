(** Attestation réunie pour une clé de longueur quelconque, en bedrock2, pour RV32IM. *)
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

(** Une clé de plus de 128 octets est remplacée, le temps de l'appel, par son SHA-512 (norme HMAC) rangé dans [hk]
    (64 octets) ; le descripteur [d] est ensuite rétabli et [hk] effacé. [ws] sert aussi à ce premier [sha512]. *)
Definition attest_any_key := func! (d, buf, ob, out, kp, ws, hk) ~> len {
  key = load4(d);
  klen = load4(d + $4);
  if ($128 < klen) {
    sha512(key, klen, hk, ws, ws + $640, kp, ws + $704, ws + $768);
    store4(d, hk);
    store4(d + $4, $64)
  };
  unpack! len = attest_measured_wiped(d, buf, ob, out, kp, ws);
  store4(d, key);
  store4(d + $4, klen);
  wipe(hk, $64)
}.
