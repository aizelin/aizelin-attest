(** Effacement des zones de travail du rapport d'attestation, en bedrock2, pour RV32IM. *)
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

Definition wipe_byte := func! (p, t) { store1(p + t, $0) }.

Definition wipe := func! (p, n) {
  t = $0;
  while t < n { wipe_byte(p, t); t = t + $1 }
}.

(** [attest_report], puis zéros dans [buf] (128 + longueur du message), [ob] (192) et [ws] (1024). *)
Definition attest_report_wiped := func! (d, buf, ob, out, kp, ws) ~> len {
  unpack! len = attest_report(d, buf, ob, out, kp, ws);
  wipe(buf, len + $128);
  wipe(ob, $192);
  wipe(ws, $1024)
}.
