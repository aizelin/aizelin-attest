(** Attestation avec mesure : l'empreinte signée est calculée par [sha512] sur l'image, puis passée à [attest_report]. *)
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

(** [d] : onze mots, les neuf de [attest_report] (key, klen, dom, dlen, n, nlen, h, o, olen) puis image, ilen.
    La zone [h] (64 octets) reçoit SHA-512 de l'image ; l'image est lue seulement. [ws] sert d'abord à [sha512] :
    W (640 octets), état (64), H (64), bourrage (256). *)
Definition attest_measured := func! (d, buf, ob, out, kp, ws) ~> len {
  sha512(load4(d + $36), load4(d + $40), load4(d + $24), ws, ws + $640, kp, ws + $704, ws + $768);
  unpack! len = attest_report(d, buf, ob, out, kp, ws)
}.
