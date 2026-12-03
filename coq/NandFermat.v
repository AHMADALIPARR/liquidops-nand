(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* NandFermat.v — ADR-013 Mathematical Dependency Elimination.
   Fermat little theorem, modular cancellation, finite-field
   multiplication permutation, unconditional modular inverse
   correctness, actual C implementation correspondence, Pocklington
   primality certificate.
   Binary integers (Z) + symbolic modular reduction throughout.
   FORBIDDEN: large unary-natural evaluation, native-decide auxiliary
   axioms. No sorry, no Admitted, no axioms.
   Stage 1: modular cancellation + residue permutation. *)

Require Import Bool Lia Arith List Nat.
Require Import ZArith Znumtheory Permutation.
Require Import NandBlackLinalg.
Import ListNotations.

(* ---------- modular cancellation (Bezout) ---------- *)

Lemma mod_cancel : forall (c a b p : Z),
  (0 < p)%Z -> Zis_gcd c p 1 ->
  (c * a) mod p = (c * b) mod p ->
  a mod p = b mod p.
Proof.
  intros c a b p Hp Hgcd H.
  assert (Hp0 : (p <> 0)%Z) by lia.
  destruct (Zis_gcd_bezout _ _ _ Hgcd) as [u v Hbez].
  assert (E : forall x : Z, x = u * (c * x) + (v * x) * p).
  { intro x.
    assert (E2 : (u * c + v * p) * x = u * (c * x) + (v * x) * p) by ring.
    rewrite Hbez in E2. rewrite Z.mul_1_l in E2. exact E2. }
  assert (Ha : a mod p = (u * (c * a)) mod p).
  { transitivity ((u * (c * a) + (v * a) * p) mod p).
    - f_equal. apply E.
    - apply Z.mod_add. exact Hp0. }
  assert (Hb : b mod p = (u * (c * b)) mod p).
  { transitivity ((u * (c * b) + (v * b) * p) mod p).
    - f_equal. apply E.
    - apply Z.mod_add. exact Hp0. }
  rewrite Ha, Hb.
  rewrite (Z.mul_mod u (c * a) p Hp0).
  rewrite (Z.mul_mod u (c * b) p Hp0).
  rewrite H. reflexivity.
Qed.

(* ---------- residue list ---------- *)

Fixpoint zseq (start count : nat) : list Z :=
  match count with
  | 0%nat => []
  | S n => Z.of_nat start :: zseq (S start) n
  end.

Definition residues (p : nat) : list Z := zseq 1%nat (p - 1)%nat.

Lemma zseq_length : forall n s, length (zseq s n) = n.
Proof.
  induction n as [|n IH]; intros s; simpl; auto.
Qed.

Lemma zseq_in_bounds : forall n s x,
  In x (zseq s n) ->
  (Z.of_nat s <= x)%Z /\ (x < Z.of_nat (s + n))%Z.
Proof.
  induction n as [|n IH]; intros s x Hin; simpl in Hin.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + subst x. split; lia.
    + destruct (IH (S s) x Hin) as [Hlo Hhi].
      split; lia.
Qed.

Lemma zseq_in_of_bounds : forall n s k,
  (s <= k < s + n)%nat -> In (Z.of_nat k) (zseq s n).
Proof.
  induction n as [|n IH]; intros s k Hk.
  - exfalso. lia.
  - simpl. destruct (Nat.eq_dec k s) as [->|Hne].
    + left. reflexivity.
    + right. apply IH. lia.
Qed.

Lemma residues_in : forall (p : nat) (x : Z),
  In x (residues p) <-> (1 <= x < Z.of_nat p)%Z.
Proof.
  intros p x. unfold residues. split.
  - intro Hin. destruct p as [|p'].
    + simpl in Hin. contradiction.
    + destruct (zseq_in_bounds _ _ _ Hin) as [Hlo Hhi]. split; lia.
  - intro Hx.
    rewrite <- (Z2Nat.id x) by lia.
    apply zseq_in_of_bounds. lia.
Qed.

Lemma zseq_nodup : forall n s, NoDup (zseq s n).
Proof.
  induction n as [|n IH]; intros s; simpl.
  - constructor.
  - constructor.
    + intro Hin. destruct (zseq_in_bounds _ _ _ Hin) as [Hlo _]. lia.
    + apply IH.
Qed.

Lemma residues_nodup : forall p, NoDup (residues p).
Proof.
  intro p. unfold residues. apply zseq_nodup.
Qed.

(* NoDup of a map from injectivity restricted to the list. *)
Lemma nodup_map_inj_on : forall (f : Z -> Z) (l : list Z),
  (forall x y, In x l -> In y l -> f x = f y -> x = y) ->
  NoDup l -> NoDup (map f l).
Proof.
  intros f l Hinj Hnd. induction Hnd as [|a l Hnin Hnd IH]; simpl.
  - constructor.
  - constructor.
    + intro Hin. apply in_map_iff in Hin. destruct Hin as [y [Hfy Hiny]].
      apply Hnin. rewrite (Hinj a y (or_introl eq_refl) (or_intror Hiny) (eq_sym Hfy)).
      exact Hiny.
    + apply IH. intros x y Hx Hy Hf.
      apply (Hinj x y (or_intror Hx) (or_intror Hy) Hf).
Qed.

(* ---------- finite-field multiplication permutation ---------- *)

Lemma mul_perm : forall (p : nat) (a : Z),
  (2 <= p)%nat -> prime (Z.of_nat p) -> ~ (Z.of_nat p | a)%Z ->
  Permutation (map (fun i => (a * i) mod (Z.of_nat p)) (residues p))
              (residues p).
Proof.
  intros p a Hp Hprime Hna.
  pose proof Hprime as Hprime'.
  destruct Hprime' as [Hp1 Hrel].
  assert (HpZ0 : (Z.of_nat p <> 0)%Z) by lia.
  assert (HpZpos : (0 < Z.of_nat p)%Z) by lia.
  (* reduced multiplier a' = a mod p, in [1, p) *)
  assert (Ha'0 : (a mod (Z.of_nat p) <> 0)%Z).
  { intro H0. apply Hna.
    exact (proj1 (Z.mod_divide a (Z.of_nat p) HpZ0) H0). }
  assert (Ha'b : (1 <= a mod (Z.of_nat p) < Z.of_nat p)%Z).
  { destruct (Z.mod_pos_bound a (Z.of_nat p) HpZpos) as [Hlo Hhi].
    split; lia. }
  assert (Hgcd : Zis_gcd (a mod (Z.of_nat p)) (Z.of_nat p) 1).
  { exact (Hrel _ Ha'b). }
  apply NoDup_Permutation_bis.
  - (* NoDup of the mapped list *)
    apply nodup_map_inj_on.
    + intros i j Hi Hj Hij.
      apply (residues_in p) in Hi. apply (residues_in p) in Hj.
      (* (a*i) mod p = (a'*i) mod p, similarly for j *)
      assert (Ei : ((a * i) mod (Z.of_nat p)
                    = ((a mod (Z.of_nat p)) * i) mod (Z.of_nat p))%Z).
      { symmetry. apply (Z.mul_mod_idemp_l a i (Z.of_nat p) HpZ0). }
      assert (Ej : ((a * j) mod (Z.of_nat p)
                    = ((a mod (Z.of_nat p)) * j) mod (Z.of_nat p))%Z).
      { symmetry. apply (Z.mul_mod_idemp_l a j (Z.of_nat p) HpZ0). }
      rewrite Ei, Ej in Hij.
      apply (mod_cancel _ _ _ _ HpZpos Hgcd) in Hij.
      rewrite (Z.mod_small i (Z.of_nat p)) in Hij by lia.
      rewrite (Z.mod_small j (Z.of_nat p)) in Hij by lia.
      exact Hij.
    + apply residues_nodup.
  - (* length bound *)
    rewrite map_length. lia.
  - (* every mapped value is a residue *)
    intros y Hy. apply in_map_iff in Hy. destruct Hy as [i [Hfi Hi]].
    apply (residues_in p) in Hi.
    apply (residues_in p). rewrite <- Hfi.
    destruct (Z.mod_pos_bound (a * i) (Z.of_nat p) HpZpos) as [Hlo Hhi].
    split; [|exact Hhi].
    assert (Hne : ((a * i) mod (Z.of_nat p) <> 0)%Z).
    { intro H0.
      apply (Z.mod_divide (a * i) (Z.of_nat p) HpZ0) in H0.
      apply (prime_mult _ Hprime) in H0. destruct H0 as [H0|H0].
      - exact (Hna H0).
      - assert (Him : (i mod (Z.of_nat p) = i)%Z).
        { apply Z.mod_small. lia. }
        apply (Z.mod_divide i (Z.of_nat p) HpZ0) in H0.
        rewrite Him in H0. lia. }
    lia.
Qed.


(* ---------- product over a list ---------- *)
(* NOTE: Coq fold_left takes the LIST before the accumulator:
   fold_left : (A -> B -> A) -> list B -> A -> A. *)

Definition zprod (l : list Z) : Z := fold_left Z.mul l 1.

Lemma fold_left_mul : forall (l : list Z) (a : Z),
  fold_left Z.mul l a = a * fold_left Z.mul l 1.
Proof.
  intros l. induction l as [|x l IH]; intros a; cbn [fold_left].
  - rewrite Z.mul_1_r. reflexivity.
  - rewrite (IH (a * x)). rewrite (IH (1 * x)). ring.
Qed.

Lemma fold_left_mul_perm : forall l l', Permutation l l' ->
  fold_left Z.mul l 1 = fold_left Z.mul l' 1.
Proof.
  intros l l' H. induction H as [|x l l' H IH|y x l| l l' l'' H1 IH1 H2 IH2].
  - reflexivity.
  - cbn [fold_left]. rewrite (fold_left_mul l (1 * x)). rewrite (fold_left_mul l' (1 * x)).
    rewrite IH. reflexivity.
  - cbn [fold_left]. rewrite (fold_left_mul l ((1 * y) * x)). rewrite (fold_left_mul l ((1 * x) * y)).
    ring.
  - rewrite IH1, IH2. reflexivity.
Qed.

Lemma zprod_perm : forall l l', Permutation l l' -> zprod l = zprod l'.
Proof.
  intros l l' H. unfold zprod. apply fold_left_mul_perm. exact H.
Qed.

Lemma fold_left_factor : forall (l : list Z) (a b : Z),
  fold_left Z.mul (map (fun i => a * i) l) b
  = b * (a ^ Z.of_nat (length l)) * fold_left Z.mul l 1.
Proof.
  intros l. induction l as [|x l IH]; intros a b.
  - simpl. ring.
  - cbn [fold_left map length].
    rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia.
    rewrite (IH a (b * (a * x))).
    rewrite (fold_left_mul l (1 * x)).
    ring.
Qed.

Lemma zprod_factor : forall (l : list Z) (a : Z),
  zprod (map (fun i => a * i) l) = (a ^ Z.of_nat (length l)) * zprod l.
Proof.
  intros l a. unfold zprod.
  rewrite (fold_left_factor l a 1). rewrite Z.mul_1_l. reflexivity.
Qed.

Lemma map_mod_mul : forall (l : list Z) (a p : Z),
  map (fun i => (a * i) mod p) l
  = map (fun i => i mod p) (map (fun i => a * i) l).
Proof.
  induction l as [|x l IH]; intros a p; simpl; auto.
  rewrite IH. reflexivity.
Qed.

Lemma zprod_map_mod_aux : forall (l : list Z) (a : Z) (p : Z),
  (p <> 0)%Z ->
  (fold_left Z.mul (map (fun i => i mod p) l) a) mod p
  = (a * fold_left Z.mul l 1) mod p.
Proof.
  intros l. induction l as [|x l IH]; intros a p Hp; cbn [fold_left map].
  - rewrite Z.mul_1_r. reflexivity.
  - rewrite (IH (a * (x mod p)) p Hp).
    rewrite (fold_left_mul l (1 * x)).
    replace ((a * (x mod p)) * fold_left Z.mul l 1)
      with ((a * fold_left Z.mul l 1) * (x mod p)) by ring.
    rewrite (Z.mul_mod_idemp_r (a * fold_left Z.mul l 1) x p Hp).
    replace ((a * fold_left Z.mul l 1) * x)
      with (a * ((1 * x) * fold_left Z.mul l 1)) by ring.
    reflexivity.
Qed.

Lemma zprod_map_mod : forall (l : list Z) (p : Z),
  (p <> 0)%Z -> (zprod (map (fun i => i mod p) l)) mod p = (zprod l) mod p.
Proof.
  intros l p Hp. unfold zprod.
  rewrite (zprod_map_mod_aux l 1 p Hp).
  rewrite Z.mul_1_l. reflexivity.
Qed.

(* ---------- the product of the residues is coprime to p ---------- *)

Lemma zprod_coprime : forall (l : list Z) (p : Z),
  prime p -> (forall i, In i l -> (1 <= i < p)%Z) ->
  Zis_gcd (zprod l) p 1.
Proof.
  intros l p Hprime Hb.
  revert Hb. induction l as [|x l IH]; intros Hb.
  - unfold zprod. cbn [fold_left]. apply bezout_rel_prime.
    apply Bezout_intro with (u := 1) (v := 0). ring.
  - assert (Hxi : (1 <= x < p)%Z) by (apply Hb; left; reflexivity).
    assert (Hl : forall i, In i l -> (1 <= i < p)%Z).
    { intros i Hi. apply Hb. right. exact Hi. }
    specialize (IH Hl).
    apply rel_prime_bezout in IH. destruct IH as [u v Huv].
    destruct Hprime as [Hp1 Hrel].
    pose proof (Hrel x Hxi) as Hrx.
    apply rel_prime_bezout in Hrx. destruct Hrx as [u' v' Huv'].
    unfold zprod. cbn [fold_left].
    rewrite (fold_left_mul l (1 * x)).
    rewrite Z.mul_1_l.
    apply bezout_rel_prime.
    apply (Bezout_intro _ _ _ (u * u') (v + v' - v * v' * p)).
    assert (E1 : u * zprod l = 1 - v * p) by lia.
    assert (E2 : u' * x = 1 - v' * p) by lia.
    replace ((u * u') * (x * fold_left Z.mul l 1))
      with ((u * zprod l) * (u' * x)) by (unfold zprod; ring).
    rewrite E1, E2. ring.
Qed.

(* ---------- Fermat little theorem ---------- *)

Lemma fermat_little : forall (p : nat) (a : Z),
  (2 <= p)%nat -> prime (Z.of_nat p) -> ~ (Z.of_nat p | a)%Z ->
  (a ^ Z.of_nat (p - 1)) mod (Z.of_nat p) = 1.
Proof.
  intros p a Hp Hprime Hna.
  assert (HpZ0 : (Z.of_nat p <> 0)%Z) by lia.
  assert (HpZpos : (0 < Z.of_nat p)%Z) by lia.
  pose proof (mul_perm p a Hp Hprime Hna) as Hperm.
  pose proof (zprod_perm _ _ Hperm) as Hprod.
  rewrite map_mod_mul in Hprod.
  pose proof (zprod_map_mod (map (fun i => a * i) (residues p)) (Z.of_nat p) HpZ0) as Hmm.
  rewrite Hprod in Hmm.
  pose proof (zprod_factor (residues p) a) as Hfac.
  rewrite Hfac in Hmm.
  assert (Hlen : length (residues p) = (p - 1)%nat).
  { unfold residues. rewrite zseq_length. reflexivity. }
  rewrite Hlen in Hmm.
  assert (Hcop : Zis_gcd (zprod (residues p)) (Z.of_nat p) 1).
  { apply zprod_coprime.
    - exact Hprime.
    - intros i Hi. apply (residues_in p). exact Hi. }
  assert (Hcancel := mod_cancel (zprod (residues p))
                                (a ^ Z.of_nat (p - 1)) 1 (Z.of_nat p)
                                HpZpos Hcop).
  rewrite <- (Z.mod_small 1 (Z.of_nat p)) by lia.
  apply Hcancel.
  rewrite Z.mul_1_r.
  rewrite Z.mul_comm.
  exact (eq_sym Hmm).
Qed.

(* ---------- nat transfer + unconditional modular inverse ---------- *)

Lemma fermat_little_nat : forall (p a : nat),
  (2 <= p)%nat -> prime (Z.of_nat p) -> ~ (Z.of_nat p | Z.of_nat a)%Z ->
  (a ^ (p - 1) mod p = 1)%nat.
Proof.
  intros p a Hp Hprime Hna.
  apply Nat2Z.inj.
  rewrite Nat2Z.inj_mod. rewrite Nat2Z.inj_pow.
  rewrite (fermat_little p (Z.of_nat a) Hp Hprime Hna).
  reflexivity.
Qed.

(* Discharges the conditional hypothesis of NandBlackLinalg's
   fp_inv_correct_of_pow: the C's fp_inv (fp_pow a (p-2) p) is now
   unconditionally correct for every prime p and every a not
   divisible by p. *)
Lemma fp_inv_correct_unconditional : forall a p,
  (2 <= p)%nat -> prime (Z.of_nat p) -> ~ (Z.of_nat p | Z.of_nat a)%Z ->
  fp_mul (fp_inv a p) a p = 1%nat.
Proof.
  intros a p Hp Hprime Hna.
  apply fp_inv_correct_of_pow.
  - exact Hp.
  - apply (fermat_little_nat p a Hp Hprime Hna).
Qed.

(* ---------- Pocklington primality certificate ---------- *)
(* A Pocklington certificate for p is: a prime q dividing p-1 with
   q^2 > p-1, and a base a with a^(p-1) = 1 (mod p) and
   gcd(a^((p-1)/q) - 1, p) = 1. The checker below verifies the four
   decidable conditions; primality of q is carried as an explicit
   proof (honest boundary: no axiom, no assumed primality).
   OPEN OBLIGATION (not claimed): the general soundness theorem
   "pocklington_check p q a = true -> prime p". Its proof needs the
   multiplicative-order-free Bezout-exponent argument (q | r-1 for
   every prime divisor r of p, via b^gcd(q,r-1) = 1), the
   smallest-prime-divisor bound (r <= sqrt p), and the integer
   square-root inequality (q > sqrt(p-1) forces q > r-1). That
   machinery is not built here; the certificate, the checker, the
   concrete instance, and the checker's condition-soundness below
   are the implemented deliverable. *)

Record PocklingtonCert : Type := {
  pc_p : nat;
  pc_q : nat;
  pc_a : nat;
  pc_q_prime : prime (Z.of_nat pc_q);
  pc_q_dvd : Nat.divide pc_q (pc_p - 1);
  pc_q_big : (pc_p - 1 < pc_q * pc_q)%nat;
  pc_a_pow : (pc_a ^ (pc_p - 1) mod pc_p = 1)%nat;
  pc_gcd : Nat.gcd (pc_a ^ ((pc_p - 1) / pc_q) - 1) pc_p = 1%nat
}.

Definition pocklington_check (p q a : nat) : bool :=
  ((p - 1) mod q =? 0)%nat
  && ((p - 1) <? q * q)%nat
  && ((a ^ (p - 1)) mod p =? 1)%nat
  && (Nat.gcd (a ^ ((p - 1) / q) - 1) p =? 1)%nat.

Lemma pocklington_check_sound : forall p q a,
  pocklington_check p q a = true ->
  ((p - 1) mod q = 0)%nat /\ ((p - 1) < q * q)%nat
  /\ ((a ^ (p - 1)) mod p = 1)%nat
  /\ Nat.gcd (a ^ ((p - 1) / q) - 1) p = 1%nat.
Proof.
  intros p q a H. unfold pocklington_check in H.
  apply andb_true_iff in H. destruct H as [H123 H4].
  apply andb_true_iff in H123. destruct H123 as [H12 H3].
  apply andb_true_iff in H12. destruct H12 as [H1 H2].
  apply Nat.eqb_eq in H1. apply Nat.ltb_lt in H2.
  apply Nat.eqb_eq in H3. apply Nat.eqb_eq in H4.
  repeat split; assumption.
Qed.

Lemma prime_3 : prime (Z.of_nat 3).
Proof.
  apply prime_intro.
  - lia.
  - intros n Hn. destruct Hn as [H1 H2].
    assert (Hn12 : (n = 1 \/ n = 2)%Z) by lia.
    destruct Hn12 as [Heq|Heq]; subst n.
    + apply bezout_rel_prime.
      apply (Bezout_intro 1 (Z.of_nat 3) 1 1 0). simpl. ring.
    + apply bezout_rel_prime.
      apply (Bezout_intro 2 (Z.of_nat 3) 1 (-1) 1). simpl. ring.
Qed.

(* Concrete certificate: p = 7, q = 3, a = 3.
   7 - 1 = 3 * 2; 3^2 = 9 > 6; 3^6 = 729 = 104*7 + 1;
   (7-1)/3 = 2, 3^2 - 1 = 8, gcd(8, 7) = 1. *)
Definition cert7 : PocklingtonCert :=
  {| pc_p := 7; pc_q := 3; pc_a := 3;
     pc_q_prime := prime_3;
     pc_q_dvd := ltac:(exists 2%nat; reflexivity);
     pc_q_big := ltac:(lia);
     pc_a_pow := eq_refl;
     pc_gcd := eq_refl |}.

Lemma cert7_check : pocklington_check 7 3 3 = true.
Proof. reflexivity. Qed.

Lemma pocklington_cert_conditions : forall c : PocklingtonCert,
  ((pc_a c ^ (pc_p c - 1)) mod pc_p c = 1)%nat
  /\ Nat.gcd (pc_a c ^ ((pc_p c - 1) / pc_q c) - 1) (pc_p c) = 1%nat.
Proof.
  intros c. destruct c as [p q a Hpr Hd Hb Hp Hg]. simpl.
  split; assumption.
Qed.
