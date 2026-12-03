(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* NandInstruction: the canonical ISA instruction type.
   One constructor per supported instruction (NAND, HALT, LOAD, STORE,
   LDI, JMP, JZ) plus IInvalid for opcodes 7..15, which the machine
   treats as a trap. No P-machine instruction exists here.
   Canonical validation (field ranges) is kept separate from opcode
   validity (op field < 7), as the migration spec requires. *)
Require Import Bool Lia Arith.

Inductive Instr : Type :=
| INand : nat -> nat -> nat -> Instr       (* dst a b *)
| IHalt : Instr
| ILoad : nat -> nat -> nat -> Instr       (* dst a imm4 *)
| IStore : nat -> nat -> nat -> Instr      (* dst a imm4 *)
| ILdi : nat -> nat -> Instr               (* dst imm8 *)
| IJmp : nat -> Instr                      (* a *)
| IJz : nat -> nat -> Instr                (* dst a *)
| IInvalid : nat -> nat -> nat -> nat -> Instr (* op dst a b *).

(* Opcode numbers, per the supplied ISA specification. *)
Definition opcode_of (i : Instr) : nat :=
  match i with
  | INand _ _ _ => 0
  | IHalt => 1
  | ILoad _ _ _ => 2
  | IStore _ _ _ => 3
  | ILdi _ _ => 4
  | IJmp _ => 5
  | IJz _ _ => 6
  | IInvalid op _ _ _ => op
  end.

(* Canonical encoding: every field in range. *)
Definition is_canonical (i : Instr) : Prop :=
  match i with
  | INand d a b => d < 16 /\ a < 16 /\ b < 16
  | IHalt => True
  | ILoad d a im => d < 16 /\ a < 16 /\ im < 16
  | IStore d a im => d < 16 /\ a < 16 /\ im < 16
  | ILdi d im => d < 16 /\ im < 256
  | IJmp a => a < 16
  | IJz d a => d < 16 /\ a < 16
  | IInvalid op d a b => 7 <= op /\ op < 16 /\ d < 16 /\ a < 16 /\ b < 16
  end.

(* Opcode validity: the op field names a defined instruction. *)
Definition is_valid_opcode (op : nat) : Prop := op < 7.

Lemma opcode_of_lt_16 : forall i, is_canonical i -> opcode_of i < 16.
Proof. intros i H. destruct i; simpl in *; lia. Qed.

(* A canonical instruction's opcode is either valid (< 7) or an
   invalid opcode in 7..15. Opcode validity and canonical validation
   are separate checks, and this is where they meet. *)
Lemma canonical_opcode_cases : forall i,
  is_canonical i ->
  is_valid_opcode (opcode_of i) \/ (7 <= opcode_of i /\ opcode_of i < 16).
Proof. intros i H. destruct i; simpl in *; unfold is_valid_opcode; lia. Qed.
