(** Compilation de [attest_report_wiped] et de ses appelés vers RV32IM par le compilateur de bedrock2 : taille du code
    et pile requise, par calcul. Ce fichier seul ne dit rien de la correction du code machine (voir WipeRiscv.v). *)
From Stdlib Require Import ZArith List String.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline compiler.util.Common.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import compiler.MemoryLayout compiler.StringNameGen compiler.MMIO bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface coqutil.Map.SortedList coqutil.Map.SortedListZ coqutil.Map.SortedListWord.
Require compiler.FlatToRiscvCommon.
From AizelinHmac Require Import WipeClosed.
Import ListNotations.
Open Scope Z_scope. Open Scope string_scope.

Local Existing Instance coqutil.Map.SortedListString.map.
Local Existing Instance coqutil.Map.SortedListString.ok.
Local Instance localsL32 : map.map Z (bits 32) := SortedListZ.map (bits 32).
Local Instance localsL32_ok : map.ok localsL32 := SortedListZ.ok _.
Local Instance RV32I_bitwidth : FlatToRiscvCommon.bitwidth_iset 32 RV32IM := eq_refl.

(** Image, table des adresses relatives et pile requise (en mots), figées par calcul. *)
Definition RES := Eval vm_compute in (compile compile_ext_call fs_wiped).
Definition instrs : list Instruction := Eval vm_compute in match RES with Success (i, _, _) => i | _ => nil end.
Definition finfo : list (string * Z) := Eval vm_compute in match RES with Success (_, f, _) => f | _ => nil end.
Definition stack_words : Z := Eval vm_compute in match RES with Success (_, _, r) => r | _ => 0 end.

Lemma compile_wiped : compile compile_ext_call fs_wiped = Success (instrs, finfo, stack_words).
Proof. vm_compute. reflexivity. Qed.

Eval vm_compute in (List.length instrs, stack_words).
Eval vm_compute in finfo.
Print Assumptions compile_wiped.
