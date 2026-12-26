(** Attestation réunie : mesurer l'image, signer le rapport, puis effacer les zones de travail, en bedrock2,
    pour RV32IM. *)
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

(** [attest_measured], puis zéros dans [buf] (128 + longueur du message), [ob] (192) et [ws] (1024). [ws] contient
    aussi ce que [sha512] y a laissé en hachant l'image. *)
Definition attest_measured_wiped := func! (d, buf, ob, out, kp, ws) ~> len {
  unpack! len = attest_measured(d, buf, ob, out, kp, ws);
  wipe(buf, len + $128);
  wipe(ob, $192);
  wipe(ws, $1024)
}.
