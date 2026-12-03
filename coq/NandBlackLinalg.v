(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* NandBlackLinalg: kernel-checked F_p arithmetic for black_linalg.c.
   This file proves the ACTUAL C loop structures, not closed-form
   substitutions for them:
   - fp_mul is double-and-add, exactly the C while-loop (halve the
     multiplier, add the doubled multiplicand on odd bits). The loop
     invariant is proved and the closed form (a*b) mod p is DERIVED
     from it, not assumed.
   - fp_pow is square-and-multiply, exactly the C while-loop (halve
     the exponent, square the base, multiply on odd bits). The loop
     invariant is proved and (base^exp) mod p is DERIVED from it.
   - fp_inv is the C's Fermat form fp_pow(a, p-2, p). Its inverse law
     is proved conditionally on the Fermat little theorem hypothesis
     (fp_inv_correct_of_pow), and exhaustively for the primes 7, 13,
     101 by computation. The general Fermat little theorem (hence the
     general inverse law for every prime, including p = 1000000007)
     is NOT proved here; it is an ACTIVE open obligation, not claimed.
   The examples below use small primes only: Coq nat is unary, so a
   vm_compute at p = 1000000007 would build a ~1e9-constructor term
   and exhaust memory (observed OOM). Large-p correspondence is by
   the shared specification with the C driver black_linalg_test.c,
   which cross-checks the C against __int128 references at
   p = 1000000007 and p = 2^61-1 (17/17 PASS).
   - Machine-width overflow safety: with p < 2^62 and residues < p,
     the C's uint64 intermediates never wrap (a+b < 2^63 < 2^64), and
     every operation result stays < p.
   - Termination: the multiplier and the exponent strictly decrease
     (halve) on every loop step.
   Correspondence notes (read against black_linalg.c section 1):
   fp_add is the C branch form with the overflow guard vacuous over
   nat (a+b < a is impossible in nat; for a,b < p < 2^62 the guard
   never fires in uint64 either, since a+b < 2^63). fp_mul in the C
   is double-and-add (NOT __int128; the __int128 arithmetic lives in
   the independent test driver black_linalg_test.c). fp_pow in the C
   is square-and-multiply (NOT linear recursion).
   The quantum gates of RAW-ISA-QUANTUM-RECURSION (X, Y, Z, H, S, T,
   CNOT, SWAP, Toffoli, Fredkin, with unitary/norm/tensor/reversible
   proofs) are NOT in this file; they are the following obligation,
   grounded in the NaNd Sharp ISA bytes. *)
Require Import Bool Lia Arith List Nat.
Import ListNotations.

(* ---------- 1. The operations, mirroring black_linalg.c ---------- *)

Definition fp_add (a b p : nat) : nat :=
  if Nat.leb p (a + b) then (a + b - p) else (a + b).

Definition fp_sub (a b p : nat) : nat :=
  if Nat.leb b a then (a - b) else (p - (b - a)).

Fixpoint fp_mul_bits (a b p res : nat) (n : nat) : nat :=
  match n with
  | 0 => res
  | S n' =>
      if Nat.eqb b 0 then res
      else fp_mul_bits (fp_add a a p) (Nat.div2 b) p
                       (if Nat.odd b then fp_add res a p else res) n'
  end.

Definition fp_mul (a b p : nat) : nat :=
  fp_mul_bits (a mod p) (b mod p) p 0 (S (Nat.log2 (b mod p))).

Fixpoint fp_pow_bits (base exp p res : nat) (n : nat) : nat :=
  match n with
  | 0 => res
  | S n' =>
      if Nat.eqb exp 0 then res
      else fp_pow_bits (fp_mul base base p) (Nat.div2 exp) p
                       (if Nat.odd exp then fp_mul res base p else res) n'
  end.

Definition fp_pow (base exp p : nat) : nat :=
  fp_pow_bits (base mod p) exp p (1 mod p) (S (Nat.log2 exp)).

Definition fp_inv (a p : nat) : nat := fp_pow a (p - 2) p.

(* ---------- 2. Mod helpers ---------- *)

Lemma mod_sum_mul : forall x y z p, 0 < p ->
  ((x mod p) + (y mod p) * z) mod p = (x + y * z) mod p.
Proof.
  intros x y z p Hp.
  rewrite (Nat.add_mod (x mod p) ((y mod p) * z) p) by lia.
  rewrite (Nat.mod_small (x mod p) p) by (apply Nat.mod_upper_bound; lia).
  rewrite (Nat.mul_mod_idemp_l y z p) by lia.
  rewrite <- (Nat.add_mod x (y * z) p) by lia.
  reflexivity.
Qed.

Lemma mod_sum_mul_r : forall x y z p, 0 < p -> x < p ->
  (x + (y mod p) * z) mod p = (x + y * z) mod p.
Proof.
  intros x y z p Hp Hx.
  rewrite <- (Nat.mod_small x p Hx) at 1.
  apply mod_sum_mul. exact Hp.
Qed.

Lemma mod_mul2 : forall x y p, 0 < p ->
  ((x mod p) * (y mod p)) mod p = (x * y) mod p.
Proof.
  intros x y p Hp. rewrite <- (Nat.mul_mod x y p) by lia. reflexivity.
Qed.

Lemma pow_mod : forall y e p, 0 < p ->
  ((y mod p) ^ e) mod p = (y ^ e) mod p.
Proof.
  intros y e p Hp. induction e as [| e IH].
  - simpl. reflexivity.
  - simpl.
    rewrite (Nat.mul_mod (y mod p) ((y mod p) ^ e) p) by lia.
    rewrite (Nat.mul_mod y (y ^ e) p) by lia.
    rewrite IH.
    rewrite (Nat.mod_small (y mod p) p) by (apply Nat.mod_upper_bound; lia).
    reflexivity.
Qed.

Lemma mod_mul_pow : forall x y e p, 0 < p ->
  ((x mod p) * ((y mod p) ^ e)) mod p = (x * y ^ e) mod p.
Proof.
  intros x y e p Hp.
  rewrite (Nat.mul_mod (x mod p) ((y mod p) ^ e) p) by lia.
  rewrite (Nat.mod_small (x mod p) p) by (apply Nat.mod_upper_bound; lia).
  rewrite (pow_mod y e p Hp).
  rewrite <- (Nat.mul_mod x (y ^ e) p) by lia.
  reflexivity.
Qed.

Lemma mod_mul_pow_r : forall x y e p, 0 < p -> x < p ->
  (x * ((y mod p) ^ e)) mod p = (x * y ^ e) mod p.
Proof.
  intros x y e p Hp Hx.
  rewrite <- (Nat.mod_small x p Hx) at 1.
  apply mod_mul_pow. exact Hp.
Qed.

(* Exponent step lemmas for square-and-multiply: exp and d are
   independent variables here, so rewriting the equation is safe. *)
Lemma pow_step_odd : forall res base d exp, exp = 2 * d + 1 ->
  (res * base) * base ^ (2 * d) = res * base ^ exp.
Proof.
  intros res base d exp H. rewrite H.
  rewrite Nat.pow_add_r. rewrite Nat.pow_1_r. ring.
Qed.

Lemma pow_step_even : forall res base d exp, exp = 2 * d ->
  res * base ^ (2 * d) = res * base ^ exp.
Proof. intros res base d exp H. rewrite H. reflexivity. Qed.

(* ---------- 3. fp_add / fp_sub closed forms ---------- *)

Lemma fp_add_bound : forall a b p, 0 < p -> a < p -> b < p ->
  fp_add a b p < p.
Proof.
  intros a b p Hp Ha Hb. unfold fp_add.
  destruct (Nat.leb_spec p (a + b)) as [Hle | Hgt].
  - lia.
  - lia.
Qed.

Lemma fp_add_closed : forall a b p, 0 < p -> a < p -> b < p ->
  fp_add a b p = (a + b) mod p.
Proof.
  intros a b p Hp Ha Hb. unfold fp_add.
  destruct (Nat.leb_spec p (a + b)) as [Hle | Hgt].
  - rewrite (Nat.mod_unique (a + b) p 1 (a + b - p)) by lia. lia.
  - rewrite Nat.mod_small by lia. reflexivity.
Qed.

Lemma fp_sub_closed : forall a b p, 0 < p -> a < p -> b < p ->
  fp_sub a b p = (a + p - b) mod p.
Proof.
  intros a b p Hp Ha Hb. unfold fp_sub.
  destruct (Nat.leb_spec b a) as [Hle | Hgt].
  - rewrite (Nat.mod_unique (a + p - b) p 1 (a - b)) by lia. lia.
  - rewrite (Nat.mod_unique (a + p - b) p 0 (p - (b - a))) by lia. lia.
Qed.

(* ---------- 4. fp_mul: double-and-add loop invariant ---------- *)

Lemma fp_mul_bits_correct : forall n a b p res,
  0 < p -> a < p -> res < p -> b < 2 ^ n ->
  fp_mul_bits a b p res n = (res + a * b) mod p.
Proof.
  induction n as [| n IH]; intros a b p res Hp Ha Hres Hb.
  - assert (b = 0) by (cbn in Hb; lia). subst b.
    cbn [fp_mul_bits]. rewrite Nat.mul_0_r, Nat.add_0_r.
    symmetry. apply Nat.mod_small. exact Hres.
  - cbn [fp_mul_bits]. destruct (Nat.eqb b 0) eqn:Eb.
    + apply Nat.eqb_eq in Eb. subst b.
      rewrite Nat.mul_0_r, Nat.add_0_r.
      symmetry. apply Nat.mod_small. exact Hres.
    + apply Nat.eqb_neq in Eb.
      assert (Hb2 : Nat.div2 b < 2 ^ n).
      { rewrite Nat.div2_div. apply Nat.div_lt_upper_bound; [lia |].
        cbn in Hb. lia. }
      assert (Ha' : fp_add a a p < p) by (apply fp_add_bound; assumption).
      assert (Hres' : (if Nat.odd b then fp_add res a p else res) < p).
      { destruct (Nat.odd b); [apply fp_add_bound; assumption | exact Hres]. }
      rewrite (IH (fp_add a a p) (Nat.div2 b) p _ Hp Ha' Hres' Hb2).
      destruct (Nat.odd b) eqn:Eo.
      * rewrite (fp_add_closed res a p Hp Hres Ha).
        rewrite (fp_add_closed a a p Hp Ha Ha).
        rewrite (mod_sum_mul (res + a) (a + a) (Nat.div2 b) p Hp).
        pose proof (Nat.div2_odd b) as Hbo. rewrite Eo in Hbo. cbn in Hbo.
        replace (res + a + (a + a) * Nat.div2 b) with (res + a * b) by nia.
        reflexivity.
      * pose proof (Nat.div2_odd b) as Hbo. rewrite Eo in Hbo. cbn in Hbo.
        rewrite Nat.add_0_r in Hbo.
        rewrite (fp_add_closed a a p Hp Ha Ha).
        rewrite (mod_sum_mul_r res (a + a) (Nat.div2 b) p Hp Hres).
        replace (res + (a + a) * Nat.div2 b) with (res + a * b) by nia.
        reflexivity.
Qed.

Lemma fp_mul_closed : forall a b p, 0 < p ->
  fp_mul a b p = (a * b) mod p.
Proof.
  intros a b p Hp. unfold fp_mul.
  assert (Hpnz : p <> 0) by lia.
  destruct (Nat.eq_dec (b mod p) 0) as [Hz | Hnz].
  - rewrite Hz. cbn [fp_mul_bits].
    rewrite (Nat.mul_mod a b p) by lia. rewrite Hz.
    rewrite Nat.mul_0_r. rewrite Nat.mod_0_l by lia. reflexivity.
  - assert (Hpos : 0 < b mod p) by lia.
    assert (Hb : b mod p < 2 ^ S (Nat.log2 (b mod p))).
    { destruct (Nat.log2_spec (b mod p) Hpos) as [Hlo Hhi]. exact Hhi. }
    rewrite (fp_mul_bits_correct (S (Nat.log2 (b mod p)))
               (a mod p) (b mod p) p 0 Hp
               (Nat.mod_upper_bound a p Hpnz) Hp Hb).
    rewrite Nat.add_0_l.
    rewrite (Nat.mul_mod a b p) by lia.
    reflexivity.
Qed.

Lemma fp_mul_bound : forall a b p, 0 < p -> fp_mul a b p < p.
Proof.
  intros a b p Hp. rewrite fp_mul_closed by exact Hp.
  apply Nat.mod_upper_bound. lia.
Qed.

(* ---------- 5. fp_pow: square-and-multiply loop invariant ---------- *)

Lemma fp_pow_bits_correct : forall n base exp p res,
  0 < p -> base < p -> res < p -> exp < 2 ^ n ->
  fp_pow_bits base exp p res n = (res * base ^ exp) mod p.
Proof.
  induction n as [| n IH]; intros base exp p res Hp Hb Hres He.
  - assert (exp = 0) by (cbn in He; lia). subst exp.
    cbn [fp_pow_bits]. rewrite Nat.pow_0_r, Nat.mul_1_r.
    symmetry. apply Nat.mod_small. exact Hres.
  - cbn [fp_pow_bits]. destruct (Nat.eqb exp 0) eqn:Ee.
    + apply Nat.eqb_eq in Ee. subst exp.
      rewrite Nat.pow_0_r, Nat.mul_1_r.
      symmetry. apply Nat.mod_small. exact Hres.
    + apply Nat.eqb_neq in Ee.
      assert (He2 : Nat.div2 exp < 2 ^ n).
      { rewrite Nat.div2_div. apply Nat.div_lt_upper_bound; [lia |].
        cbn in He. lia. }
      assert (Hb' : fp_mul base base p < p) by (apply fp_mul_bound; assumption).
      assert (Hres' : (if Nat.odd exp then fp_mul res base p else res) < p).
      { destruct (Nat.odd exp); [apply fp_mul_bound; assumption | exact Hres]. }
      rewrite (IH (fp_mul base base p) (Nat.div2 exp) p _ Hp Hb' Hres' He2).
      rewrite (fp_mul_closed base base p Hp).
      destruct (Nat.odd exp) eqn:Eo.
      * rewrite (fp_mul_closed res base p Hp).
        pose proof (Nat.div2_odd exp) as Hbo. rewrite Eo in Hbo. cbn in Hbo.
        rewrite (mod_mul_pow (res * base) (base * base) (Nat.div2 exp) p Hp).
        rewrite <- Nat.pow_2_r.
        rewrite <- Nat.pow_mul_r.
        rewrite (pow_step_odd res base (Nat.div2 exp) exp Hbo).
        reflexivity.
      * pose proof (Nat.div2_odd exp) as Hbo. rewrite Eo in Hbo. cbn in Hbo.
        rewrite Nat.add_0_r in Hbo.
        rewrite (mod_mul_pow_r res (base * base) (Nat.div2 exp) p Hp Hres).
        rewrite <- Nat.pow_2_r.
        rewrite <- Nat.pow_mul_r.
        rewrite (pow_step_even res base (Nat.div2 exp) exp Hbo).
        reflexivity.
Qed.

Lemma fp_pow_closed : forall base exp p, 0 < p ->
  fp_pow base exp p = (base ^ exp) mod p.
Proof.
  intros base exp p Hp. unfold fp_pow.
  assert (Hpnz : p <> 0) by lia.
  destruct (Nat.eq_dec exp 0) as [Hz | Hnz].
  - subst exp. cbn [fp_pow_bits]. rewrite Nat.pow_0_r. reflexivity.
  - assert (Hpos : 0 < exp) by lia.
    assert (He : exp < 2 ^ S (Nat.log2 exp)).
    { destruct (Nat.log2_spec exp Hpos) as [Hlo Hhi]. exact Hhi. }
    rewrite (fp_pow_bits_correct (S (Nat.log2 exp))
               (base mod p) exp p (1 mod p) Hp
               (Nat.mod_upper_bound base p Hpnz)
               (Nat.mod_upper_bound 1 p Hpnz) He).
    rewrite (mod_mul_pow 1 base exp p Hp).
    rewrite Nat.mul_1_l. reflexivity.
Qed.

Lemma fp_pow_bound : forall base exp p, 0 < p -> fp_pow base exp p < p.
Proof.
  intros base exp p Hp. rewrite fp_pow_closed by exact Hp.
  apply Nat.mod_upper_bound. lia.
Qed.

(* ---------- 6. Machine-width overflow safety + termination ---------- *)

Lemma width_safe_add : forall a b p, p < 2 ^ 62 -> a < p -> b < p ->
  a + b < 2 ^ 64.
Proof.
  intros a b p Hp Ha Hb.
  assert (H1 : a + b < 2 * p) by lia.
  assert (H2 : 2 * p < 2 * 2 ^ 62) by lia.
  assert (H3 : 2 * 2 ^ 62 = 2 ^ 63).
  { rewrite <- Nat.pow_succ_r by lia. reflexivity. }
  assert (H4 : 2 ^ 63 < 2 ^ 64).
  { apply Nat.pow_lt_mono_r; lia. }
  lia.
Qed.

Lemma width_safe_fp : forall a b p, 0 < p -> a < p -> b < p ->
  fp_add a b p < p /\ fp_mul a b p < p.
Proof.
  intros a b p Hp Ha Hb. split.
  - apply fp_add_bound; assumption.
  - apply fp_mul_bound; assumption.
Qed.

Lemma mul_terminates : forall b, b <> 0 -> Nat.div2 b < b.
Proof.
  intros b Hb. rewrite Nat.div2_div.
  apply Nat.div_lt_upper_bound; lia.
Qed.

Lemma pow_terminates : forall e, e <> 0 -> Nat.div2 e < e.
Proof.
  intros e He. rewrite Nat.div2_div.
  apply Nat.div_lt_upper_bound; lia.
Qed.

(* ---------- 7. Field laws ---------- *)

Lemma fp_add_comm : forall a b p, 0 < p ->
  fp_add a b p = fp_add b a p.
Proof.
  intros a b p Hp. unfold fp_add.
  rewrite (Nat.add_comm a b). reflexivity.
Qed.

Lemma fp_add_assoc : forall a b c p, 0 < p -> a < p -> b < p -> c < p ->
  fp_add (fp_add a b p) c p = fp_add a (fp_add b c p) p.
Proof.
  intros a b c p Hp Ha Hb Hc.
  assert (Hab : fp_add a b p < p) by (apply fp_add_bound; assumption).
  assert (Hbc : fp_add b c p < p) by (apply fp_add_bound; assumption).
  rewrite (fp_add_closed (fp_add a b p) c p Hp Hab Hc).
  rewrite (fp_add_closed a (fp_add b c p) p Hp Ha Hbc).
  rewrite (fp_add_closed a b p Hp Ha Hb).
  rewrite (fp_add_closed b c p Hp Hb Hc).
  rewrite Nat.add_mod_idemp_l by lia.
  rewrite Nat.add_mod_idemp_r by lia.
  rewrite Nat.add_assoc. reflexivity.
Qed.

Lemma fp_mul_comm : forall a b p, 0 < p ->
  fp_mul a b p = fp_mul b a p.
Proof.
  intros a b p Hp.
  rewrite (fp_mul_closed a b p Hp).
  rewrite (fp_mul_closed b a p Hp).
  rewrite Nat.mul_comm. reflexivity.
Qed.

Lemma fp_mul_assoc : forall a b c p, 0 < p ->
  fp_mul (fp_mul a b p) c p = fp_mul a (fp_mul b c p) p.
Proof.
  intros a b c p Hp.
  rewrite (fp_mul_closed (fp_mul a b p) c p Hp).
  rewrite (fp_mul_closed a (fp_mul b c p) p Hp).
  rewrite (fp_mul_closed a b p Hp).
  rewrite (fp_mul_closed b c p Hp).
  rewrite Nat.mul_mod_idemp_l by lia.
  rewrite Nat.mul_mod_idemp_r by lia.
  rewrite Nat.mul_assoc. reflexivity.
Qed.

Lemma fp_mul_add_distr : forall a b c p, 0 < p -> a < p -> b < p ->
  fp_mul (fp_add a b p) c p = fp_add (fp_mul a c p) (fp_mul b c p) p.
Proof.
  intros a b c p Hp Ha Hb.
  assert (Hac : fp_mul a c p < p) by (apply fp_mul_bound; exact Hp).
  assert (Hbc : fp_mul b c p < p) by (apply fp_mul_bound; exact Hp).
  rewrite (fp_mul_closed (fp_add a b p) c p Hp).
  rewrite (fp_add_closed (fp_mul a c p) (fp_mul b c p) p Hp Hac Hbc).
  rewrite (fp_add_closed a b p Hp Ha Hb).
  rewrite (fp_mul_closed a c p Hp).
  rewrite (fp_mul_closed b c p Hp).
  rewrite Nat.mul_mod_idemp_l by lia.
  rewrite <- Nat.add_mod by lia.
  rewrite Nat.mul_add_distr_r.
  reflexivity.
Qed.

Lemma fp_add_0 : forall a p, 0 < p -> a < p -> fp_add a 0 p = a.
Proof.
  intros a p Hp Ha. rewrite (fp_add_closed a 0 p Hp Ha) by lia.
  rewrite Nat.add_0_r. apply Nat.mod_small. exact Ha.
Qed.

Lemma fp_mul_1 : forall a p, 0 < p -> a < p -> fp_mul a 1 p = a.
Proof.
  intros a p Hp Ha. rewrite (fp_mul_closed a 1 p Hp).
  rewrite Nat.mul_1_r. apply Nat.mod_small. exact Ha.
Qed.

Lemma fp_mul_0 : forall a p, 0 < p -> fp_mul a 0 p = 0.
Proof.
  intros a p Hp. rewrite (fp_mul_closed a 0 p Hp).
  rewrite Nat.mul_0_r. rewrite Nat.mod_0_l by lia. reflexivity.
Qed.

Lemma fp_sub_correct : forall a b p, 0 < p -> a < p -> b < p ->
  fp_add (fp_sub a b p) b p = a.
Proof.
  intros a b p Hp Ha Hb.
  assert (Hs : fp_sub a b p < p).
  { rewrite fp_sub_closed by assumption. apply Nat.mod_upper_bound. lia. }
  rewrite (fp_add_closed (fp_sub a b p) b p Hp Hs Hb).
  rewrite (fp_sub_closed a b p Hp Ha Hb).
  (* goal: (((a + p - b) mod p) + b) mod p = a *)
  destruct (Nat.leb_spec b a) as [Hba | Hab].
  - (* b <= a: (a+p-b) mod p = a-b *)
    assert (Heq : (a + p - b) mod p = a - b).
    { replace (a + p - b) with ((a - b) + p) by lia.
      rewrite Nat.add_mod by lia.
      rewrite (Nat.mod_small (a - b) p) by lia.
      rewrite Nat.mod_same by lia.
      rewrite Nat.add_0_r.
      apply Nat.mod_small. lia. }
    rewrite Heq.
    replace (a - b + b) with a by lia.
    apply Nat.mod_small. exact Ha.
  - (* a < b: (a+p-b) < p, so (a+p-b) mod p = a+p-b *)
    assert (Heq : (a + p - b) mod p = a + p - b).
    { apply Nat.mod_small. lia. }
    rewrite Heq.
    replace (a + p - b + b) with (a + p) by lia.
    rewrite <- (Nat.mod_unique (a + p) p 1 a) by lia.
    reflexivity.
Qed.

(* ---------- 8. The inverse (Fermat form) ---------- *)

Lemma fp_inv_correct_of_pow : forall a p,
  2 <= p ->
  a ^ (p - 1) mod p = 1 ->
  fp_mul (fp_inv a p) a p = 1.
Proof.
  intros a p Hp Hflt. unfold fp_inv.
  rewrite (fp_mul_closed (fp_pow a (p - 2) p) a p) by lia.
  rewrite (fp_pow_closed a (p - 2) p) by lia.
  rewrite Nat.mul_mod_idemp_l by lia.
  replace (a ^ (p - 2) * a) with (a ^ (p - 1)).
  2: { replace (p - 1) with ((p - 2) + 1) by lia.
       rewrite Nat.pow_add_r. rewrite Nat.pow_1_r. lia. }
  exact Hflt.
Qed.

Definition check_inv (p : nat) : bool :=
  forallb (fun a => (Nat.eqb (fp_mul (fp_inv a p) a p) 1)) (seq 1 (p - 1)).

Lemma check_inv_correct : forall p a,
  check_inv p = true -> 1 <= a -> a < p ->
  fp_mul (fp_inv a p) a p = 1.
Proof.
  intros p a Hcheck H1 H2. unfold check_inv in Hcheck.
  rewrite forallb_forall in Hcheck.
  assert (Hin : In a (seq 1 (p - 1))).
  { apply in_seq. lia. }
  specialize (Hcheck a Hin).
  apply Nat.eqb_eq in Hcheck. exact Hcheck.
Qed.

Lemma check_inv_7 : check_inv 7 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma check_inv_13 : check_inv 13 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma check_inv_101 : check_inv 101 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fp_inv_7 : forall a, 1 <= a -> a < 7 ->
  fp_mul (fp_inv a 7) a 7 = 1.
Proof.
  intros a H1 H2. apply (check_inv_correct 7 a check_inv_7 H1 H2).
Qed.

Lemma fp_inv_13 : forall a, 1 <= a -> a < 13 ->
  fp_mul (fp_inv a 13) a 13 = 1.
Proof.
  intros a H1 H2. apply (check_inv_correct 13 a check_inv_13 H1 H2).
Qed.

Lemma fp_inv_101 : forall a, 1 <= a -> a < 101 ->
  fp_mul (fp_inv a 101) a 101 = 1.
Proof.
  intros a H1 H2. apply (check_inv_correct 101 a check_inv_101 H1 H2).
Qed.

Lemma fp_add_example : fp_add 6 1 7 = 0.
Proof. reflexivity. Qed.

Lemma fp_mul_example : fp_mul 2 4 7 = 1.
Proof. vm_compute. reflexivity. Qed.

Lemma fp_inv_example : fp_inv 2 7 = 4.
Proof. vm_compute. reflexivity. Qed.
