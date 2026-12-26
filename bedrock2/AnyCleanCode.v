(** Enveloppe RV32IM écrite à la main, placée juste après l'image compilée d'[attest_any_key] : elle appelle la fonction
    puis efface la pile et les registres de travail (même forme que CleanCode.v, avec une pile plus grande). Tailles et
    positions vérifiées par calcul ; la correction est dans AnyCleanRiscv.v. *)
From Stdlib Require Import ZArith List String.
Require Import riscv.Spec.Decode riscv.Utility.InstructionCoercions.
Require Import coqutil.Map.Interface coqutil.Map.SortedList.
From AizelinHmac Require Import AnyKeySize CleanCode.
Import ListNotations.
Open Scope Z_scope.
Local Existing Instance coqutil.Map.SortedListString.map.

(** Pile : la pile du code compilé ([stack_words]) et le mot où l'enveloppe garde [ra]. *)
Definition any_frame_words : nat := 171.
Definition any_frame_bytes : Z := 684.
(** Entrée de l'enveloppe et de la fonction appelée, en octets depuis le début de l'image. *)
Definition any_clean_pos : Z := 7200.
Definition any_callee_pos : Z := 6724.

(* appel : [ra] sauvé sur la pile, fonction appelée, [ra] rechargé *)
Definition any_wrap_call : list Instruction :=
  [ IInstruction (Addi 2 2 (-4));
    IInstruction (Sw 2 1 0);
    IInstruction (Jal 1 (any_callee_pos - (any_clean_pos + 8)));
    IInstruction (Lw 1 2 0);
    IInstruction (Addi 2 2 4) ].
(* les mots sous [sp], du plus haut au plus bas *)
Definition any_wrap_stack : list Instruction :=
  List.map (fun i => IInstruction (Sw 2 0 (-4 * Z.of_nat i))) (seq 1 171).

Definition any_wrapper : list Instruction := any_wrap_call ++ any_wrap_stack ++ wrap_regs ++ wrap_ret.
Definition any_clean_instrs : list Instruction := instrs ++ any_wrapper.

(* L'enveloppe commence juste après l'image compilée et vise bien [attest_any_key]. *)
Lemma any_clean_pos_ok : 4 * Z.of_nat (List.length instrs) = any_clean_pos.
Proof. vm_compute. reflexivity. Qed.
Lemma any_callee_pos_ok : map.get (map.of_list finfo) "attest_any_key"%string = Some any_callee_pos.
Proof. vm_compute. reflexivity. Qed.
Lemma any_frame_bytes_ok : any_frame_bytes = 4 * stack_words + 4 /\ any_frame_bytes = 4 * Z.of_nat any_frame_words.
Proof. vm_compute. split; reflexivity. Qed.

Print Assumptions any_clean_pos_ok.
Print Assumptions any_callee_pos_ok.
Print Assumptions any_frame_bytes_ok.
