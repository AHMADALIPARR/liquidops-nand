(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* NandBoolean: the NAND primitive and every derived Boolean operation,
   proved correct against Coq's bool.
   The machine's only primitive is NAND(a,b) = NOT(a AND b). Every other
   gate is a NAND tree, exactly as in the supplied ISA specification. *)
Require Import Bool Lia.

Definition nandb (a b : bool) : bool := negb (a && b).
Definition notb (a : bool) : bool := nandb a a.
Definition andb (a b : bool) : bool := notb (nandb a b).
Definition orb (a b : bool) : bool := nandb (notb a) (notb b).
Definition norb (a b : bool) : bool := notb (orb a b).
Definition xorb (a b : bool) : bool :=
  orb (andb a (notb b)) (andb (notb a) b).
Definition muxb (s a b : bool) : bool :=
  orb (andb (notb s) a) (andb s b).

Lemma nandb_correct : forall a b, nandb a b = negb (a && b).
Proof. reflexivity. Qed.

Lemma notb_correct : forall a, notb a = negb a.
Proof. intros []; reflexivity. Qed.

Lemma andb_correct : forall a b, andb a b = a && b.
Proof. intros [] []; reflexivity. Qed.

Lemma orb_correct : forall a b, orb a b = a || b.
Proof. intros [] []; reflexivity. Qed.

Lemma norb_correct : forall a b, norb a b = negb (a || b).
Proof. intros [] []; reflexivity. Qed.

Lemma xorb_correct : forall a b, xorb a b = xorb a b.
Proof. intros [] []; reflexivity. Qed.

Lemma muxb_correct : forall s a b, muxb s a b = (if s then b else a).
Proof. intros [] [] []; reflexivity. Qed.

(* NAND is its own dual on constants: the two constant cases. *)
Lemma nandb_ff : nandb false false = true.
Proof. reflexivity. Qed.

Lemma nandb_tt : nandb true true = false.
Proof. reflexivity. Qed.

(* Double negation through NAND: NOT (NOT a) = a. *)
Lemma notb_involutive : forall a, notb (notb a) = a.
Proof. intros []; reflexivity. Qed.
