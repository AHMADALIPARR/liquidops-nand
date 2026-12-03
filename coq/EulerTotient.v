(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* EulerTotient.v *)
(* ADR-029 Fermat Mathematical Expansion, module 4 (after FermatNumbers.v, *)
(* FermatFactorization.v, MultiplicativeOrder.v). Imports FermatNumbers.v, *)
(* NandFermat.v, NandPocklington.v, FermatFactorization.v, *)
(* MultiplicativeOrder.v. *)
(* Constructions: *)
(*   A. Euler's totient phi n as the count of residues 0 <= k < n with *)
(*      gcd k n = 1, via a filtered seq list (the units of Z/nZ). *)
(*   B. phi 1 = 1, phi n > 0 for n > 0, phi p = p - 1 for prime p. *)
(*   C. Coprimality is multiplicative: gcd (a*b) n = 1 from gcd a n = 1 *)
(*      and gcd b n = 1 (Gauss, no Bezout). *)
(*   D. Multiplication by a unit permutes the units (injectivity by *)
(*      Gauss + a NoDup/inclusion/length pigeonhole, no modular inverse). *)
(*   E. Euler's theorem: a^(phi n) = 1 mod n for gcd a n = 1, n > 1, *)
(*      by the permuted-product argument; the order of a divides phi n. *)
(* Verification: coqc exit 0, coqchk exit 0, Print Assumptions closed, *)
(* l0_gate.pl ADMIT, SHA3-512 provenance. *)

Require Import Bool Lia Arith List Nat.
Require Import ZArith Znumtheory Permutation.
Require Import FermatNumbers NandFermat NandPocklington FermatFactorization MultiplicativeOrder.
Import ListNotations.

(* A. The units and the totient. *)

Definition units (n : nat) : list nat :=
  filter (fun k => Nat.eqb (Nat.gcd k n) 1) (seq 0 n).

Definition phi (n : nat) : nat := length (units n).

Lemma in_units : forall n k,
  In k (units n) <-> (k < n)%nat /\ Nat.gcd k n = 1%nat.
Proof.
  intros n k. unfold units. split.
  - intros H. apply filter_In in H. destruct H as [Hseq Heqb].
    apply in_seq in Hseq. apply Nat.eqb_eq in Heqb.
    split; [lia | exact Heqb].
  - intros [Hlt Hgcd]. apply filter_In. split.
    + apply in_seq. split; lia.
    + apply Nat.eqb_eq. exact Hgcd.
Qed.

Lemma units_nodup : forall n, NoDup (units n).
Proof.
  intros n. unfold units. apply NoDup_filter. apply seq_NoDup.
Qed.

Lemma units_bound : forall n k, In k (units n) -> (k < n)%nat.
Proof. intros n k H. apply in_units in H. destruct H as [H _]. exact H. Qed.

Lemma units_gcd : forall n k, In k (units n) -> Nat.gcd k n = 1%nat.
Proof. intros n k H. apply in_units in H. destruct H as [_ H]. exact H. Qed.

(* B. Values of phi. *)

Lemma phi_1 : phi 1 = 1%nat.
Proof. reflexivity. Qed.

Lemma phi_pos : forall n, (0 < n)%nat -> (0 < phi n)%nat.
Proof.
  intros n Hn. destruct n as [|n'].
  - lia.
  - destruct n' as [|n''].
    + rewrite phi_1. lia.
    + assert (Hin : In 1%nat (units (S (S n'')))).
      { apply in_units. split; [lia|].
        apply Nat.bezout_1_gcd. exists 1%nat, 0%nat. lia. }
      unfold phi. destruct (units (S (S n''))) as [|x xs] eqn:Eu.
      * destruct Hin.
      * simpl. lia.
Qed.

Lemma gcd_1_iff : forall a b,
  Nat.gcd a b = 1%nat <->
  (forall d, Nat.divide d a -> Nat.divide d b -> Nat.divide d 1%nat).
Proof.
  intros a b. split.
  - intros Hg d Hda Hdb. rewrite <- Hg.
    apply Nat.gcd_greatest; assumption.
  - intros H.
    assert (Hg1 : Nat.divide (Nat.gcd a b) 1%nat).
    { apply H. apply Nat.gcd_divide_l. apply Nat.gcd_divide_r. }
    apply Nat.divide_1_r in Hg1. exact Hg1.
Qed.

Lemma gcd_1_of_prime_lt : forall k p,
  prime (Z.of_nat p) -> (0 < k)%nat -> (k < p)%nat ->
  Nat.gcd k p = 1%nat.
Proof.
  intros k p Hpr Hk0 Hkp.
  assert (Hp1 : (1 < Z.of_nat p)%Z) by (destruct Hpr as [H1 _]; exact H1).
  apply gcd_1_iff. intros d Hdk Hdp.
  assert (HZd : (Z.of_nat d | Z.of_nat p)%Z).
  { destruct Hdp as [c Hc]. exists (Z.of_nat c).
    rewrite Hc. apply Nat2Z.inj_mul. }
  destruct (prime_divisors (Z.of_nat p) Hpr (Z.of_nat d) HZd)
    as [Hd|[Hd|[Hd|Hd]]].
  - pose proof (Nat2Z.is_nonneg d) as Hnn. lia.
  - assert (Hd1 : d = 1%nat).
    { apply Nat2Z.inj. rewrite Hd. reflexivity. }
    subst d. apply Nat.divide_1_l.
  - assert (Hdp2 : d = p).
    { apply Nat2Z.inj. exact Hd. }
    subst d. destruct Hdk as [c Hc].
    destruct c as [|c'].
    + rewrite Nat.mul_0_l in Hc. lia.
    + exfalso. rewrite Hc in Hkp. nia.
  - pose proof (Nat2Z.is_nonneg d) as Hnn.
    pose proof (Nat2Z.is_nonneg p) as Hnp. lia.
Qed.

Lemma phi_prime : forall p,
  prime (Z.of_nat p) -> phi p = (p - 1)%nat.
Proof.
  intros p Hpr.
  assert (Hp1 : (1 < Z.of_nat p)%Z) by (destruct Hpr as [H1 _]; exact H1).
  assert (Hp2 : (2 <= p)%nat) by lia.
  assert (Hperm : Permutation (units p) (seq 1 (p - 1))).
  { apply NoDup_Permutation.
    - apply units_nodup.
    - apply seq_NoDup.
    - intros k. split.
      + intros Hk. apply in_units in Hk. destruct Hk as [Hlt Hgcd].
        apply in_seq. split; [|lia].
        destruct k as [|k']; [|lia].
        exfalso. rewrite Nat.gcd_0_l in Hgcd. lia.
      + intros Hk. apply in_seq in Hk. destruct Hk as [H1k Hk2].
        apply in_units. split.
        * lia.
        * apply gcd_1_of_prime_lt; [exact Hpr | lia | lia]. }
  unfold phi. rewrite (Permutation_length Hperm). apply seq_length.
Qed.

(* C. Coprimality is multiplicative (Gauss, no Bezout). *)

Lemma gcd_mul_1 : forall a b n,
  Nat.gcd a n = 1%nat -> Nat.gcd b n = 1%nat ->
  Nat.gcd (a * b) n = 1%nat.
Proof.
  intros a b n Hga Hgb.
  apply gcd_1_iff. intros d Hdab Hdn.
  assert (Hgda : Nat.gcd d a = 1%nat).
  { apply gcd_1_iff. intros e Hed Hea.
    assert (Hen : Nat.divide e n).
    { destruct Hed as [c1 Hc1]. destruct Hdn as [c2 Hc2].
      exists (c2 * c1)%nat. rewrite Hc2, Hc1. ring. }
    rewrite <- Hga. apply Nat.gcd_greatest; assumption. }
  assert (Hdb : Nat.divide d b).
  { apply (Nat.gauss d a b); assumption. }
  rewrite <- Hgb. apply Nat.gcd_greatest; assumption.
Qed.

(* D. Multiplication by a unit permutes the units. *)

Lemma mod_eq_divide_sub : forall x y n,
  (y <= x)%nat -> (x mod n = y mod n)%nat -> (n <> 0)%nat ->
  Nat.divide n (x - y)%nat.
Proof.
  intros x y n Hyx Hmod Hn0.
  assert (H0 : ((x - y) mod n = 0)%nat).
  { assert (Hxy : x = (y + (x - y))%nat) by lia.
    rewrite Hxy in Hmod.
    rewrite Nat.Div0.add_mod in Hmod.
    pose proof (Nat.mod_upper_bound y n Hn0) as Hry.
    pose proof (Nat.mod_upper_bound (x - y) n Hn0) as Hrs.
    assert (Hdm : (y mod n + (x - y) mod n)%nat
                = (n * ((y mod n + (x - y) mod n) / n) + y mod n)%nat).
    { pose proof (Nat.div_mod (y mod n + (x - y) mod n) n Hn0) as Hd.
      rewrite Hmod in Hd. exact Hd. }
    assert (Hq : ((y mod n + (x - y) mod n) / n = 0)%nat).
    { destruct (((y mod n + (x - y) mod n) / n))%nat as [|q'] eqn:Eq.
      - reflexivity.
      - exfalso. nia. }
    rewrite Hq in Hdm. simpl in Hdm. lia. }
  apply (proj1 (Nat.Lcm0.mod_divide (x - y) n)). exact H0.
Qed.

Lemma mulmod_inj : forall a n k1 k2,
  (1 < n)%nat -> Nat.gcd a n = 1%nat ->
  (k1 < n)%nat -> (k2 < n)%nat ->
  ((a * k1) mod n = (a * k2) mod n)%nat -> k1 = k2.
Proof.
  intros a n k1 k2 Hn Hga Hk1 Hk2 Hmod.
  destruct (le_lt_dec k2 k1) as [Hle|Hlt].
  - assert (Hdiv : Nat.divide n (a * (k1 - k2))%nat).
    { assert (Hsub : (a * (k1 - k2) = a * k1 - a * k2)%nat).
      { apply Nat.mul_sub_distr_l. }
      assert (Hd : Nat.divide n (a * k1 - a * k2)%nat).
      { apply (mod_eq_divide_sub (a * k1) (a * k2) n).
        - apply Nat.mul_le_mono_l. exact Hle.
        - exact Hmod.
        - lia. }
      rewrite Hsub. exact Hd. }
    assert (Hdiv2 : Nat.divide n (k1 - k2)%nat).
    { apply (Nat.gauss n a (k1 - k2)).
      - exact Hdiv.
      - rewrite Nat.gcd_comm. exact Hga. }
    destruct Hdiv2 as [c Hc].
    destruct c as [|c'].
    + rewrite Nat.mul_0_l in Hc. lia.
    + exfalso. nia.
  - assert (Hdiv : Nat.divide n (a * (k2 - k1))%nat).
    { assert (Hsub : (a * (k2 - k1) = a * k2 - a * k1)%nat).
      { apply Nat.mul_sub_distr_l. }
      assert (Hd : Nat.divide n (a * k2 - a * k1)%nat).
      { apply (mod_eq_divide_sub (a * k2) (a * k1) n).
        - apply Nat.mul_le_mono_l. lia.
        - symmetry. exact Hmod.
        - lia. }
      rewrite Hsub. exact Hd. }
    assert (Hdiv2 : Nat.divide n (k2 - k1)%nat).
    { apply (Nat.gauss n a (k2 - k1)).
      - exact Hdiv.
      - rewrite Nat.gcd_comm. exact Hga. }
    destruct Hdiv2 as [c Hc].
    destruct c as [|c'].
    + rewrite Nat.mul_0_l in Hc. lia.
    + exfalso. nia.
Qed.

Lemma NoDup_map_on : forall (f : nat -> nat) (l : list nat),
  (forall x y, In x l -> In y l -> f x = f y -> x = y) ->
  NoDup l -> NoDup (map f l).
Proof.
  intros f l Hinj Hnd. induction Hnd as [|x l Hnotin Hnd IH].
  - simpl. constructor.
  - simpl. constructor.
    + intros Hin. apply in_map_iff in Hin.
      destruct Hin as [y [Hfy Hiny]].
      assert (Hxy : x = y).
      { apply (Hinj x y); [simpl; auto | simpl; auto | symmetry; exact Hfy]. }
      subst y. apply Hnotin. exact Hiny.
    + apply IH. intros x' y' Hx' Hy' Hf. apply Hinj; simpl; auto.
Qed.

Lemma mulmod_perm : forall a n,
  (1 < n)%nat -> Nat.gcd a n = 1%nat ->
  Permutation (map (fun k => ((a * k) mod n)%nat) (units n)) (units n).
Proof.
  intros a n Hn Hga.
  assert (Hn0 : (n <> 0)%nat) by lia.
  apply NoDup_Permutation_bis.
  - apply NoDup_map_on.
    + intros x y Hx Hy Hf.
      apply (mulmod_inj a n x y Hn Hga).
      * apply units_bound. exact Hx.
      * apply units_bound. exact Hy.
      * exact Hf.
    + apply units_nodup.
  - rewrite map_length. lia.
  - intros z Hz. apply in_map_iff in Hz. destruct Hz as [k [Hfk Hk]].
    simpl in Hfk. subst z. apply in_units. split.
    + apply Nat.mod_upper_bound. exact Hn0.
    + rewrite Nat.Lcm0.gcd_mod. rewrite Nat.gcd_comm.
      apply gcd_mul_1; [exact Hga | apply units_gcd; exact Hk].
Qed.

(* E. Euler's theorem, by the permuted-product argument. *)

Definition prod (l : list nat) : nat := fold_right Nat.mul 1%nat l.

Lemma prod_nil : prod [] = 1%nat.
Proof. reflexivity. Qed.

Lemma prod_cons : forall x l, prod (x :: l) = (x * prod l)%nat.
Proof. intros. reflexivity. Qed.

Lemma map_cons' : forall (f : nat -> nat) x l,
  map f (x :: l) = (f x :: map f l)%list.
Proof. intros. reflexivity. Qed.

Lemma length_cons' : forall (x : nat) l, length (x :: l) = S (length l).
Proof. intros. reflexivity. Qed.

Lemma prod_map_mul : forall a l,
  prod (map (fun k => (a * k)%nat) l) = (a ^ length l * prod l)%nat.
Proof.
  intros a l. induction l as [|x xs IH].
  - reflexivity.
  - rewrite map_cons'. rewrite prod_cons. rewrite IH.
    rewrite length_cons'. rewrite Nat.pow_succ_r by lia.
    rewrite prod_cons. ring.
Qed.

Lemma prod_mod_map : forall n l,
  (n <> 0)%nat ->
  ((prod (map (fun k => (k mod n)%nat) l)) mod n
   = (prod l) mod n)%nat.
Proof.
  intros n l Hn0. induction l as [|x xs IH].
  - reflexivity.
  - rewrite map_cons'. rewrite prod_cons. rewrite prod_cons.
    rewrite Nat.Div0.mul_mod_idemp_l by lia.
    rewrite <- Nat.Div0.mul_mod_idemp_r by lia.
    rewrite IH.
    rewrite Nat.Div0.mul_mod_idemp_r by lia.
    reflexivity.
Qed.

Lemma prod_perm : forall l l',
  Permutation l l' -> prod l = prod l'.
Proof.
  intros l l' H. induction H as [|x l l' H IH| x y l| l l' l'' H1 IH1 H2 IH2].
  - reflexivity.
  - rewrite !prod_cons. rewrite IH. reflexivity.
  - rewrite !prod_cons. ring.
  - rewrite IH1, IH2. reflexivity.
Qed.

Lemma gcd_prod_1 : forall n l,
  (forall k, In k l -> Nat.gcd k n = 1%nat) ->
  Nat.gcd (prod l) n = 1%nat.
Proof.
  intros n l. induction l as [|x xs IH]; intros H.
  - simpl. reflexivity.
  - rewrite prod_cons. apply gcd_mul_1.
    + apply H. simpl. auto.
    + apply IH. intros k Hk. apply H. simpl. auto.
Qed.

Lemma pow_pos : forall a m, (0 < a)%nat -> (0 < a ^ m)%nat.
Proof.
  intros a m Ha. induction m as [|m IH].
  - rewrite Nat.pow_0_r. lia.
  - rewrite Nat.pow_succ_r by lia. nia.
Qed.

Lemma mod_cancel : forall q p n,
  (0 < q)%nat -> (1 < n)%nat -> Nat.gcd p n = 1%nat ->
  ((q * p) mod n = (1 * p) mod n)%nat -> (q mod n = 1)%nat.
Proof.
  intros q p n Hq0 Hn Hgcd Hmod.
  assert (Hn0 : (n <> 0)%nat) by lia.
  assert (Hle : (1 * p <= q * p)%nat) by nia.
  assert (Hdiv : Nat.divide n (q * p - 1 * p)%nat).
  { apply (mod_eq_divide_sub (q * p) (1 * p) n Hle Hmod Hn0). }
  assert (Hsub : (q * p - 1 * p = (q - 1) * p)%nat).
  { rewrite Nat.mul_sub_distr_r. rewrite Nat.mul_1_l. reflexivity. }
  rewrite Hsub in Hdiv.
  assert (Hdiv2 : Nat.divide n (q - 1)%nat).
  { apply (Nat.gauss n p (q - 1)).
    - rewrite Nat.mul_comm in Hdiv. exact Hdiv.
    - rewrite Nat.gcd_comm. exact Hgcd. }
  assert (Hmod0 : ((q - 1) mod n = 0)%nat).
  { apply (proj2 (Nat.Lcm0.mod_divide (q - 1) n)). exact Hdiv2. }
  assert (Hq : (q = (q - 1) + 1)%nat) by lia.
  rewrite Hq. rewrite Nat.Div0.add_mod. rewrite Hmod0.
  rewrite (Nat.mod_small 1 n) by lia.
  simpl. apply Nat.mod_small. lia.
Qed.

Lemma euler_theorem : forall a n,
  (1 < n)%nat -> Nat.gcd a n = 1%nat ->
  ((a ^ phi n) mod n = 1)%nat.
Proof.
  intros a n Hn Hga.
  assert (Hn0 : (n <> 0)%nat) by lia.
  assert (Ha : (0 < a)%nat).
  { destruct a as [|a']; [|lia].
    rewrite Nat.gcd_0_l in Hga. lia. }
  assert (Hperm : Permutation (map (fun k => ((a * k) mod n)%nat) (units n)) (units n)).
  { apply mulmod_perm; assumption. }
  assert (Hprod : (prod (map (fun k => ((a * k) mod n)%nat) (units n)) = prod (units n))%nat).
  { apply prod_perm. exact Hperm. }
  assert (Hkey : ((a ^ phi n * prod (units n)) mod n = (prod (units n)) mod n)%nat).
  { unfold phi.
    rewrite <- (prod_map_mul a (units n)).
    rewrite <- (prod_mod_map n (map (fun k => (a * k)%nat) (units n)) Hn0).
    rewrite map_map. cbn beta.
    rewrite Hprod.
    reflexivity. }
  assert (HgP : Nat.gcd (prod (units n)) n = 1%nat).
  { apply gcd_prod_1. intros k Hk. apply units_gcd. exact Hk. }
  assert (HQ : (0 < a ^ phi n)%nat).
  { apply pow_pos. exact Ha. }
  assert (Hkey2 : ((a ^ phi n * prod (units n)) mod n
                  = (1 * prod (units n)) mod n)%nat).
  { rewrite Nat.mul_1_l. exact Hkey. }
  apply (mod_cancel (a ^ phi n) (prod (units n)) n HQ Hn HgP Hkey2).
Qed.

(* F. The order of a divides phi n. *)

Lemma ord_dvd_phi : forall (a n d : nat),
  (1 < n)%nat -> Nat.gcd a n = 1%nat ->
  (0 < d)%nat ->
  ((Z.of_nat a ^ Z.of_nat d) mod (Z.of_nat n) = 1)%Z ->
  (forall k : nat, ((Z.of_nat a ^ Z.of_nat k) mod (Z.of_nat n) = 1)%Z ->
    Nat.divide d k) ->
  Nat.divide d (phi n).
Proof.
  intros a n d Hn Hga Hd0 Hd Hmin.
  apply Hmin.
  assert (HEz : ((Z.of_nat a ^ Z.of_nat (phi n)) mod (Z.of_nat n) = 1)%Z).
  { pose proof (euler_theorem a n Hn Hga) as HE.
    apply (f_equal Z.of_nat) in HE.
    rewrite Nat2Z.inj_mod in HE.
    rewrite Nat2Z.inj_pow in HE.
    change (Z.of_nat 1%nat) with 1%Z in HE. exact HE. }
  exact HEz.
Qed.

Lemma ord_dvd_pred_phi : forall (a p d : nat),
  prime (Z.of_nat p) -> Nat.gcd a p = 1%nat ->
  (0 < d)%nat ->
  ((Z.of_nat a ^ Z.of_nat d) mod (Z.of_nat p) = 1)%Z ->
  (forall k : nat, ((Z.of_nat a ^ Z.of_nat k) mod (Z.of_nat p) = 1)%Z ->
    Nat.divide d k) ->
  Nat.divide d (p - 1)%nat.
Proof.
  intros a p d Hpr Hga Hd0 Hd Hmin.
  assert (Hp : (1 < p)%nat) by (destruct Hpr as [H1 _]; lia).
  rewrite <- (phi_prime p Hpr).
  apply (ord_dvd_phi a p d); assumption.
Qed.
