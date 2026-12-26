(** HMAC-SHA-512 en bedrock2, pour RV32IM, au-dessus de [sha512] (aizelin-secure-boot, [Sha512Code.v]). *)
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

(** [dst[t]] = octet [t] de la clé complétée par des zéros, xor [x]. *)
Definition xpad_step := func! (dst, key, klen, t, x) {
  if (t < klen) { b = load1(key + t) } else { b = $0 };
  store1(dst + t, b ^ x)
}.

(** [out] (64 octets) = HMAC-SHA-512 de [len] octets sous la clé [key] de [klen] <= 128 octets.
    [buf] : 128 octets libres puis le message ; [ob] : 192 octets de travail ; [kp] : constantes K (640 octets, en lecture) ;
    [ws] : 1024 octets de travail (échéancier 0, état de travail 640, état de hachage 704, blocs finaux 768). *)
Definition hmac_sha512 := func! (key, klen, buf, len, ob, out, kp, ws) {
  t = $0;
  while t < $128 { xpad_step(buf, key, klen, t, $0x36); t = t + $1 };
  sha512(buf, len + $128, ob + $128, ws, ws + $640, kp, ws + $704, ws + $768);
  t = $0;
  while t < $128 { xpad_step(ob, key, klen, t, $0x5c); t = t + $1 };
  sha512(ob, $192, out, ws, ws + $640, kp, ws + $704, ws + $768)
}.
