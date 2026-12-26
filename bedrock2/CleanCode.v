(** Enveloppe RV32IM écrite à la main, placée juste après l'image compilée : elle appelle [attest_measured_wiped]
    puis efface la pile et les registres de travail. Tailles et positions vérifiées par calcul ; la correction est
    dans CleanRiscv.v. *)
From Stdlib Require Import ZArith List.
Require Import riscv.Spec.Decode riscv.Utility.InstructionCoercions.
From AizelinHmac Require Import FullSize.
Import ListNotations.
Open Scope Z_scope.

(** Pile : [frame_words] mots, soit la pile du code compilé ([stack_words]) et le mot où l'enveloppe garde [ra]. *)
Definition frame_words : nat := 150.
Definition frame_bytes : Z := 600.
(** Entrée de l'enveloppe et de la fonction appelée, en octets depuis le début de l'image. *)
Definition clean_pos : Z := 6836.
Definition callee_pos : Z := 6180.

(* Registres sauvegardés par l'appelant, sauf [ra] (1, rechargé) et [a0] (10, le résultat). *)
Definition scrubbed : list Z := [5; 6; 7; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31].

(* appel : [ra] sauvé sur la pile, fonction appelée, [ra] rechargé *)
Definition wrap_call : list Instruction :=
  [ IInstruction (Addi 2 2 (-4));
    IInstruction (Sw 2 1 0);
    IInstruction (Jal 1 (callee_pos - (clean_pos + 8)));
    IInstruction (Lw 1 2 0);
    IInstruction (Addi 2 2 4) ].
(* les mots sous [sp], du plus haut au plus bas *)
Definition wrap_stack : list Instruction :=
  List.map (fun i => IInstruction (Sw 2 0 (-4 * Z.of_nat i))) (seq 1 150).
Definition wrap_regs : list Instruction := List.map (fun r => IInstruction (Addi r 0 0)) scrubbed.
Definition wrap_ret : list Instruction := [ IInstruction (Jalr 0 1 0) ].

Definition wrapper : list Instruction := wrap_call ++ wrap_stack ++ wrap_regs ++ wrap_ret.
Definition clean_instrs : list Instruction := instrs ++ wrapper.

(* L'enveloppe commence juste après l'image compilée. *)
Lemma clean_pos_ok : 4 * Z.of_nat (List.length instrs) = clean_pos.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_bytes_ok : frame_bytes = 4 * stack_words + 4 /\ frame_bytes = 4 * Z.of_nat frame_words.
Proof. vm_compute. split; reflexivity. Qed.

Print Assumptions clean_pos_ok.
Print Assumptions frame_bytes_ok.
