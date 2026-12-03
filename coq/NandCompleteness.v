(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* NandCompleteness: NAND is functionally complete.
   Every two-variable Boolean function is a NAND expression over its
   two inputs. The proof enumerates all sixteen truth tables and
   exhibits each one as an OR of minterms, where every gate is a NAND
   tree (NOT, AND and OR are all built from NAND below). This is the
   constructive content the symbolic engine and the NAND# lowering
   rely on: any Boolean operation lowers to NANDs. *)
Require Import Bool Lia Arith.
Require Import NandBoolean.

Inductive NExpr : Type :=
| NVar0 : NExpr
| NVar1 : NExpr
| NConst : bool -> NExpr
| NNand : NExpr -> NExpr -> NExpr.

Fixpoint neval (e : NExpr) (x y : bool) : bool :=
  match e with
  | NVar0 => x
  | NVar1 => y
  | NConst b => b
  | NNand e1 e2 => nandb (neval e1 x y) (neval e2 x y)
  end.

(* Derived gates, all NAND trees. *)
Definition NNot (e : NExpr) : NExpr := NNand e e.
Definition NAnd (e1 e2 : NExpr) : NExpr :=
  NNand (NNand e1 e2) (NNand e1 e2).
Definition NOr (e1 e2 : NExpr) : NExpr :=
  NNand (NNand e1 e1) (NNand e2 e2).

Lemma neval_not : forall e x y, neval (NNot e) x y = negb (neval e x y).
Proof. intros e x y. exact (notb_correct (neval e x y)). Qed.

Lemma neval_and : forall e1 e2 x y,
  neval (NAnd e1 e2) x y = neval e1 x y && neval e2 x y.
Proof. intros e1 e2 x y. exact (andb_correct (neval e1 x y) (neval e2 x y)). Qed.

Lemma neval_or : forall e1 e2 x y,
  neval (NOr e1 e2) x y = neval e1 x y || neval e2 x y.
Proof. intros e1 e2 x y. exact (orb_correct (neval e1 x y) (neval e2 x y)). Qed.

(* Minterms. *)
Definition m11 : NExpr := NAnd NVar0 NVar1.
Definition m10 : NExpr := NAnd NVar0 (NNot NVar1).
Definition m01 : NExpr := NAnd (NNot NVar0) NVar1.
Definition m00 : NExpr := NAnd (NNot NVar0) (NNot NVar1).

Ltac solve_case Htt Htf Hft Hff :=
  intros x y; destruct x; destruct y; simpl;
  [rewrite Htt | rewrite Htf | rewrite Hft | rewrite Hff]; reflexivity.

Lemma nand_complete_2 : forall f : bool -> bool -> bool,
  exists e : NExpr, forall x y, neval e x y = f x y.
Proof.
  intros f.
  destruct (f true true) eqn:Htt; destruct (f true false) eqn:Htf;
  destruct (f false true) eqn:Hft; destruct (f false false) eqn:Hff.
  - exists (NOr m11 (NOr m10 (NOr m01 m00))). solve_case Htt Htf Hft Hff.
  - exists (NOr m11 (NOr m10 m01)). solve_case Htt Htf Hft Hff.
  - exists (NOr m11 (NOr m10 m00)). solve_case Htt Htf Hft Hff.
  - exists (NOr m11 m10). solve_case Htt Htf Hft Hff.
  - exists (NOr m11 (NOr m01 m00)). solve_case Htt Htf Hft Hff.
  - exists (NOr m11 m01). solve_case Htt Htf Hft Hff.
  - exists (NOr m11 m00). solve_case Htt Htf Hft Hff.
  - exists m11. solve_case Htt Htf Hft Hff.
  - exists (NOr m10 (NOr m01 m00)). solve_case Htt Htf Hft Hff.
  - exists (NOr m10 m01). solve_case Htt Htf Hft Hff.
  - exists (NOr m10 m00). solve_case Htt Htf Hft Hff.
  - exists m10. solve_case Htt Htf Hft Hff.
  - exists (NOr m01 m00). solve_case Htt Htf Hft Hff.
  - exists m01. solve_case Htt Htf Hft Hff.
  - exists m00. solve_case Htt Htf Hft Hff.
  - exists (NConst false). solve_case Htt Htf Hft Hff.
Qed.

(* The NAND expression for a function computes it, by construction. *)
Lemma nand_complete_1 : forall f : bool -> bool,
  exists e : NExpr, forall x, neval e x false = f x.
Proof.
  intros f.
  destruct (f true) eqn:Ht; destruct (f false) eqn:Hf.
  - exists (NConst true). intros x. destruct x; simpl; [rewrite Ht | rewrite Hf]; reflexivity.
  - exists NVar0. intros x. destruct x; simpl; [rewrite Ht | rewrite Hf]; reflexivity.
  - exists (NNot NVar0). intros x. destruct x; simpl; [rewrite Ht | rewrite Hf]; reflexivity.
  - exists (NConst false). intros x. destruct x; simpl; [rewrite Ht | rewrite Hf]; reflexivity.
Qed.
