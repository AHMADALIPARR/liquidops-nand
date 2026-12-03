(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* FermatFactorization.v *)
(* ADR-033 Fermat Factorization, parent ADR-029 (Fermat Mathematical *)
(* Expansion). Imports FermatNumbers.v, NandFermat.v, NandPocklington.v. *)
(* Constructions: *)
(*   A. Difference-of-squares identity and odd integer factorization *)
(*      correspondence. *)
(*   B. Fermat factorization search: boolean square test, bounded search, *)
(*      soundness, existence of a witness, the half bound, and two *)
(*      fuel bounds (from 0 and from Z.sqrt n). *)
(*   C. Fermat prime-divisor order: the order of 2 mod p is 2^(n+1). *)
(*   D. Euler divisibility and the general Fermat factor form *)
(*      p = k * 2^(n+1) + 1. *)
(*   E. F5 = 641 * 6700417, F5 compositeness, prime 641 (constructive *)
(*      trial division), prime 6700417 (Pocklington chain via 17449 *)
(*      and 727). *)
(* Open obligation, recorded by ADR-033: the k * 2^(n+2) + 1 refinement *)
(* of the factor form needs the second supplement to quadratic *)
(* reciprocity (2 is a quadratic residue mod p); that supplement is *)
(* NOT assumed and NOT proved anywhere in this file. The module proves *)
(* the k * 2^(n+1) + 1 form from the order. *)
(* Verification: coqc exit 0, coqchk exit 0, Print Assumptions closed, *)
(* l0_gate.pl ADMIT, SHA3-512 provenance. *)

Require Import Bool Lia Arith List Nat.
Require Import ZArith Znumtheory Permutation.
Require Import FermatNumbers.
Require Import NandFermat.
Require Import NandPocklington.

Import ListNotations.
Open Scope Z_scope.

(* ============================================================ *)
(* Section A. Difference of squares and odd factorization.    *)
(* ============================================================ *)

Lemma diff_sq : forall a b : Z, a ^ 2 - b ^ 2 = (a - b) * (a + b).
Proof. intros a b. ring. Qed.

Lemma diff_sq_factor : forall s t n : Z,
  s ^ 2 - t ^ 2 = n -> (s - t) * (s + t) = n.
Proof. intros s t n H. rewrite <- diff_sq. exact H. Qed.

Lemma odd_factor_diff_sq : forall n : Z,
  Z.Odd n -> (0 <= n)%Z ->
  exists s t : Z, (s - t) * (s + t) = n /\ 0 <= t.
Proof.
  intros n [m ->] Hn.
  exists (m + 1). exists m.
  split; [| lia].
  replace ((m + 1 - m) * (m + 1 + m)) with (2 * m + 1) by ring.
  reflexivity.
Qed.

(* The factorization correspondence, both directions. The forward *)
(* direction uses that a factor of an odd integer is odd: if a were *)
(* even, a * b would be even while n is odd. No claim is made that *)
(* every odd n > 1 factors nontrivially; that would be false. *)
Lemma odd_factor_correspondence : forall n a b : Z,
  Z.Odd n -> (a * b = n)%Z ->
  exists s t : Z, (s - t) * (s + t) = n /\ s - t = a /\ s + t = b.
Proof.
  intros n a b Hodd Hab.
  destruct Hodd as [m Hm].
  assert (Haodd : Z.Odd a).
  { destruct (Z.Even_or_Odd a) as [[k Hk]|Ho]; [|exact Ho].
    exfalso. subst a. rewrite Hm in Hab.
    replace (2 * k * b) with (2 * (k * b)) in Hab by ring. lia. }
  assert (Hbodd : Z.Odd b).
  { destruct (Z.Even_or_Odd b) as [[l Hl]|Ho]; [|exact Ho].
    exfalso. subst b. rewrite Hm in Hab.
    replace (a * (2 * l)) with (2 * (a * l)) in Hab by ring. lia. }
  destruct Haodd as [i Hi]. destruct Hbodd as [j Hj].
  exists (i + j + 1). exists (j - i).
  split; [| split].
  - replace ((i + j + 1 - (j - i)) * (i + j + 1 + (j - i)))
      with (a * b) by (subst a b; ring).
    exact Hab.
  - subst a. ring.
  - subst b. ring.
Qed.

Lemma diff_sq_factor_correspondence : forall n s t : Z,
  (s - t) * (s + t) = n ->
  exists a b : Z, (a * b = n)%Z /\ a = s - t /\ b = s + t.
Proof.
  intros n s t H. exists (s - t). exists (s + t).
  repeat split; reflexivity || exact H.
Qed.

(* ============================================================ *)
(* Section B. Fermat factorization search.                    *)
(* ============================================================ *)

Definition is_square (x : Z) : bool := (Z.sqrt x ^ 2 =? x)%Z.

Lemma is_square_true : forall x : Z,
  is_square x = true -> Z.sqrt x ^ 2 = x.
Proof.
  intros x H. unfold is_square in H. apply Z.eqb_eq in H. exact H.
Qed.

Definition fermat_step_check (n s : Z) : bool :=
  is_square (s * s - n).

Fixpoint fermat_search (n : Z) (fuel : nat) (s : Z) : option (Z * Z) :=
  match fuel with
  | 0%nat => None
  | S fuel' =>
      if fermat_step_check n s then
        let t := Z.sqrt (s * s - n) in Some (s - t, s + t)
      else fermat_search n fuel' (s + 1)
  end.

Lemma fermat_search_sound : forall n fuel s a b,
  fermat_search n fuel s = Some (a, b) -> a * b = n.
Proof.
  intros n fuel. induction fuel as [|fuel IH]; intros s a b H.
  - cbn [fermat_search] in H. discriminate.
  - cbn [fermat_search] in H.
    destruct (fermat_step_check n s) eqn:E.
    + injection H as Ha Hb. subst a b.
      unfold fermat_step_check in E.
      apply is_square_true in E.
      replace ((s - Z.sqrt (s * s - n)) * (s + Z.sqrt (s * s - n)))
        with (s * s - Z.sqrt (s * s - n) ^ 2) by ring.
      rewrite E. ring.
    + apply (IH (s + 1)). exact H.
Qed.

Lemma fermat_search_finds : forall n k s,
  (exists j : nat, (j <= k)%nat /\ fermat_step_check n (s + Z.of_nat j) = true) ->
  fermat_search n (S k) s <> None.
Proof.
  intros n k. induction k as [|k IH]; intros s [j [Hj Hcheck]].
  - assert (j = 0%nat) by lia. subst j.
    cbn [fermat_search].
    replace (s + Z.of_nat 0) with s in Hcheck by (cbn; lia).
    rewrite Hcheck. discriminate.
  - destruct (fermat_step_check n s) eqn:E.
    + cbn [fermat_search]. rewrite E. discriminate.
    + cbn [fermat_search]. rewrite E.
      apply IH.
      destruct j as [|j'].
      * exfalso.
        replace (s + Z.of_nat 0) with s in Hcheck by (cbn; lia).
        rewrite E in Hcheck. discriminate.
      * exists j'. split; [lia|].
        replace (s + 1 + Z.of_nat j')
          with (s + Z.of_nat (S j')) by (rewrite Nat2Z.inj_succ; lia).
        exact Hcheck.
Qed.

Lemma fermat_check_half : forall n : Z,
  Z.Odd n -> fermat_step_check n ((n + 1) / 2) = true.
Proof.
  intros n [m ->].
  unfold fermat_step_check, is_square.
  replace ((2 * m + 1 + 1) / 2) with (m + 1).
  2: { replace (2 * m + 1 + 1) with ((m + 1) * 2) by ring.
       rewrite Z.div_mul by lia. reflexivity. }
  replace ((m + 1) * (m + 1) - (2 * m + 1)) with (m * m) by ring.
  destruct (Z_le_gt_dec 0 m) as [Hm|Hm].
  - rewrite Z.sqrt_square by lia.
    rewrite Z.pow_2_r. apply Z.eqb_eq. reflexivity.
  - assert (Hsq : Z.sqrt (m * m) = - m).
    { replace (m * m) with ((- m) * (- m)) by ring.
      rewrite Z.sqrt_square by lia. reflexivity. }
    rewrite Hsq. rewrite Z.pow_2_r. apply Z.eqb_eq. ring.
Qed.

Lemma sqrt_le_half : forall n : Z,
  (1 <= n)%Z -> Z.sqrt n <= (n + 1) / 2.
Proof.
  intros n Hn.
  pose proof (Z.sqrt_spec n ltac:(lia)) as Hspec.
  cbn in Hspec. destruct Hspec as [H1 H2].
  assert (H2s : 2 * Z.sqrt n <= n + 1) by nia.
  assert (Hdm : n + 1 = 2 * ((n + 1) / 2) + (n + 1) mod 2).
  { apply Z.div_mod. lia. }
  pose proof (Z.mod_pos_bound (n + 1) 2 ltac:(lia)) as Hr.
  lia.
Qed.

Lemma fermat_search_finds_from : forall n s : Z,
  Z.Odd n -> (1 < n)%Z ->
  s <= (n + 1) / 2 ->
  fermat_search n (S (Z.to_nat ((n + 1) / 2 - s))) s <> None.
Proof.
  intros n s Hodd Hn1 Hs.
  apply fermat_search_finds.
  exists (Z.to_nat ((n + 1) / 2 - s)). split.
  - lia.
  - replace (s + Z.of_nat (Z.to_nat ((n + 1) / 2 - s)))
      with ((n + 1) / 2).
    + apply fermat_check_half. exact Hodd.
    + rewrite Z2Nat.id by lia. lia.
Qed.

Lemma fermat_search_bound : forall n : Z,
  Z.Odd n -> (1 < n)%Z ->
  fermat_search n (S (Z.to_nat ((n + 1) / 2))) 0 <> None.
Proof.
  intros n Hodd Hn1.
  replace ((n + 1) / 2) with ((n + 1) / 2 - 0) by lia.
  apply (fermat_search_finds_from n 0 Hodd Hn1).
  pose proof (Z.div_mod (n + 1) 2 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (n + 1) 2 ltac:(lia)) as Hr.
  lia.
Qed.

Lemma fermat_search_bound_sqrt : forall n : Z,
  Z.Odd n -> (1 < n)%Z ->
  fermat_search n (S (Z.to_nat ((n + 1) / 2 - Z.sqrt n))) (Z.sqrt n) <> None.
Proof.
  intros n Hodd Hn1.
  apply (fermat_search_finds_from n (Z.sqrt n) Hodd Hn1).
  apply sqrt_le_half. lia.
Qed.

(* ============================================================ *)
(* Section C. Fermat prime-divisor order.                     *)
(* The order of 2 modulo a prime divisor p of F_n is 2^(n+1). *)
(* ============================================================ *)

Lemma divide_pow2 : forall d n : nat,
  Nat.divide d (2 ^ n)%nat -> exists k : nat, (k <= n)%nat /\ d = (2 ^ k)%nat.
Proof.
  intros d n. revert d. induction n as [|n IH]; intros d Hd.
  - exists 0%nat. split; [lia|].
    apply Nat.divide_1_r in Hd. rewrite Hd. reflexivity.
  - destruct (Nat.Even_or_Odd d) as [[d' Hd']|Ho].
    + assert (Hdc : Nat.divide d' (2 ^ n)%nat).
      { destruct Hd as [c Hc]. exists c.
        rewrite Hd' in Hc. cbn [Nat.pow] in Hc.
        apply (proj1 (Nat.mul_cancel_l (2 ^ n)%nat (c * d') 2 ltac:(lia))).
        rewrite Hc. ring. }
      destruct (IH d' Hdc) as [k [Hk Hdk]].
      exists (S k). split; [lia|]. rewrite Hd', Hdk. reflexivity.
    + assert (Hdn : Nat.divide d (2 ^ n)%nat).
      { apply (Nat.gauss d 2 (2 ^ n)%nat).
        - destruct Hd as [c Hc]. exists c. cbn [Nat.pow] in Hc. exact Hc.
        - destruct Ho as [t Ht].
          rewrite Nat.gcd_comm. rewrite <- Nat.Lcm0.gcd_mod.
          assert (Hmod : (d mod 2 = 1)%nat).
          { rewrite Ht. replace (2 * t + 1)%nat with (1 + t * 2)%nat by lia.
            rewrite Nat.Div0.mod_add. reflexivity. }
          rewrite Hmod. reflexivity. }
      destruct (IH d Hdn) as [k [Hk Hdk]].
      exists k. split; [lia|exact Hdk].
Qed.

Lemma fermat_prime_gt_2 : forall n p,
  prime (Z.of_nat p) -> (Z.of_nat p | fermat n)%Z -> (2 < Z.of_nat p)%Z.
Proof.
  intros n p Hpr Hpd.
  destruct Hpr as [HP1 _].
  destruct (Z.eq_dec (Z.of_nat p) 2) as [Heq|Hne]; [|lia].
  exfalso. rewrite Heq in Hpd.
  pose proof (fermat_odd n) as Hodd.
  apply (proj2 (Z.mod_divide (fermat n) 2 ltac:(lia))) in Hpd.
  rewrite Hodd in Hpd. discriminate.
Qed.

Lemma fermat_pow_mod_pred : forall n p,
  prime (Z.of_nat p) -> (Z.of_nat p | fermat n)%Z ->
  (2 ^ Z.of_nat (2 ^ n)) mod (Z.of_nat p) = Z.of_nat p - 1.
Proof.
  intros n p Hpr Hpd.
  destruct Hpr as [HP1 _].
  destruct Hpd as [k Hk].
  assert (E2 : (2 ^ Z.of_nat (2 ^ n) = fermat n - 1)%Z) by (unfold fermat; ring).
  assert (E : (2 ^ Z.of_nat (2 ^ n) = Z.of_nat p * (k - 1) + (Z.of_nat p - 1))%Z).
  { rewrite E2, Hk. ring. }
  rewrite E.
  replace (Z.of_nat p * (k - 1) + (Z.of_nat p - 1))
    with ((Z.of_nat p - 1) + (k - 1) * Z.of_nat p) by ring.
  rewrite Z.mod_add by lia.
  rewrite Z.mod_small by lia.
  reflexivity.
Qed.

Lemma fermat_pow2_mod : forall n p,
  prime (Z.of_nat p) -> (Z.of_nat p | fermat n)%Z ->
  (2 ^ Z.of_nat (2 ^ (n + 1))) mod (Z.of_nat p) = 1.
Proof.
  intros n p Hpr Hpd.
  assert (HP1 : (1 < Z.of_nat p)%Z) by (destruct Hpr as [H1 _]; exact H1).
  pose proof (fermat_pow_mod_pred n p Hpr Hpd) as Hm1.
  assert (He : (Z.of_nat (2 ^ (n + 1)) = Z.of_nat (2 ^ n) + Z.of_nat (2 ^ n))%Z).
  { assert (Hn : (2 ^ (n + 1) = 2 ^ n + 2 ^ n)%nat).
    { replace (n + 1)%nat with (S n) by lia. cbn [Nat.pow]. lia. }
    rewrite Hn, Nat2Z.inj_add. reflexivity. }
  rewrite He, Z.pow_add_r by lia.
  rewrite Z.mul_mod by lia. rewrite Hm1.
  replace ((Z.of_nat p - 1) * (Z.of_nat p - 1))
    with (1 + (Z.of_nat p - 2) * Z.of_nat p) by ring.
  rewrite Z.mod_add by lia.
  rewrite Z.mod_1_l by lia.
  reflexivity.
Qed.

Lemma fermat_order : forall n p,
  prime (Z.of_nat p) -> (Z.of_nat p | fermat n)%Z ->
  exists d : nat, (0 < d)%nat
    /\ (2 ^ Z.of_nat d) mod (Z.of_nat p) = 1
    /\ (forall k : nat, (2 ^ Z.of_nat k) mod (Z.of_nat p) = 1 -> Nat.divide d k)
    /\ d = (2 ^ (n + 1))%nat.
Proof.
  intros n p Hpr Hpd.
  assert (HP1 : (1 < Z.of_nat p)%Z) by (destruct Hpr as [H1 _]; exact H1).
  pose proof (fermat_prime_gt_2 n p Hpr Hpd) as HP2.
  pose proof (fermat_pow2_mod n p Hpr Hpd) as Hpow.
  assert (Hn0 : (0 < 2 ^ (n + 1))%nat).
  { apply Nat.neq_0_lt_0. apply Nat.pow_nonzero. lia. }
  destruct (ord_dvd 2 (Z.of_nat p) (2 ^ (n + 1))%nat HP1 Hn0 Hpow)
    as [d [Hd0 [Hd1 Hdiv]]].
  assert (Hdvd2 : Nat.divide d (2 ^ (n + 1))%nat) by (apply Hdiv; exact Hpow).
  assert (Hndvd : ~ Nat.divide d (2 ^ n)).
  { intro Hd2n. destruct Hd2n as [q Hq].
    assert (He : (2 ^ Z.of_nat (2 ^ n) = (2 ^ Z.of_nat d) ^ Z.of_nat q)%Z).
    { rewrite Hq, Nat2Z.inj_mul.
      rewrite (Z.mul_comm (Z.of_nat q) (Z.of_nat d)).
      rewrite <- Z.pow_mul_r by lia. reflexivity. }
    assert (H1 : ((2 ^ Z.of_nat (2 ^ n)) mod (Z.of_nat p) = 1)%Z).
    { rewrite He. apply pow1_pow; [lia | exact Hd1]. }
    pose proof (fermat_pow_mod_pred n p Hpr Hpd) as Hm1.
    rewrite H1 in Hm1. lia. }
  destruct (divide_pow2 d (n + 1) Hdvd2) as [k [Hk Hdkeq]].
  assert (Hkn : (k = n + 1)%nat).
  { destruct (le_lt_dec k n) as [Hle|Hgt]; [|lia].
    exfalso. apply Hndvd. rewrite Hdkeq.
    exists (2 ^ (n - k))%nat. rewrite <- Nat.pow_add_r.
    f_equal. lia. }
  exists d. repeat split.
  - exact Hd0.
  - exact Hd1.
  - exact Hdiv.
  - rewrite Hdkeq, Hkn. reflexivity.
Qed.

(* ============================================================ *)
(* Section D. Euler divisibility and the factor form.         *)
(* ============================================================ *)

Lemma euler_divisibility : forall n p,
  prime (Z.of_nat p) -> (Z.of_nat p | fermat n)%Z ->
  (Z.of_nat (2 ^ (n + 1)) | Z.of_nat p - 1)%Z.
Proof.
  intros n p Hpr Hpd.
  destruct (fermat_order n p Hpr Hpd) as [d [Hd0 [Hd1 [Hdiv Hdkeq]]]].
  pose proof (fermat_prime_gt_2 n p Hpr Hpd) as HP2.
  assert (Hna : ~ (Z.of_nat p | 2)%Z).
  { intro Hc.
    pose proof (Z.divide_pos_le (Z.of_nat p) 2 ltac:(lia) Hc) as Hle. lia. }
  pose proof (fermat_little_Z (Z.of_nat p) 2 ltac:(lia) Hpr Hna) as HF.
  assert (Hk : (2 ^ Z.of_nat (Z.to_nat (Z.of_nat p - 1))) mod (Z.of_nat p) = 1).
  { rewrite Z2Nat.id by lia. exact HF. }
  assert (Hdd : Nat.divide d (Z.to_nat (Z.of_nat p - 1))).
  { apply Hdiv. exact Hk. }
  apply nat_divide_Z in Hdd.
  rewrite Z2Nat.id in Hdd by lia.
  rewrite Hdkeq in Hdd. exact Hdd.
Qed.

Lemma fermat_factor_form : forall n p,
  prime (Z.of_nat p) -> (Z.of_nat p | fermat n)%Z ->
  exists k : Z, (Z.of_nat p = k * Z.of_nat (2 ^ (n + 1)) + 1)%Z.
Proof.
  intros n p Hpr Hpd.
  pose proof (euler_divisibility n p Hpr Hpd) as Hd.
  destruct Hd as [k Hk]. exists k.
  rewrite Z.mul_comm in Hk. lia.
Qed.

(* ============================================================ *)
(* Section E. F5, prime 641, prime 6700417.                  *)
(* ============================================================ *)

Lemma fermat_5_factor : (fermat 5 = 641 * 6700417)%Z.
Proof. rewrite fermat_5. reflexivity. Qed.

Lemma fermat_5_composite : ~ prime (fermat 5).
Proof.
  apply (not_prime_of_proper_divisor (fermat 5) 641).
  - lia.
  - rewrite fermat_5. lia.
  - rewrite fermat_5_factor. exists 6700417. reflexivity.
Qed.

Definition wit727 (q : Z) : Z := 5.

Lemma prime_727 : prime 727.
Proof.
  apply (pocklington_sound_gen 727 [2;3;11] wit727).
  - lia.
  - intros q Hq. simpl in Hq.
    destruct Hq as [Heq|[Heq|[Heq|[]]]]; subst q.
    + split; [lia | split; [exact prime_2 |
        split; [exists 363; reflexivity |
        split; [rewrite <- modpow_correct by lia; reflexivity |
                replace ((727 - 1) / 2)%Z with 363%Z by reflexivity;
                rewrite gcd_pow_sub_one by lia;
                rewrite <- modpow_correct by lia; reflexivity]]]].
    + split; [lia | split; [exact prime_3 |
        split; [exists 242; reflexivity |
        split; [rewrite <- modpow_correct by lia; reflexivity |
                replace ((727 - 1) / 3)%Z with 242%Z by reflexivity;
                rewrite gcd_pow_sub_one by lia;
                rewrite <- modpow_correct by lia; reflexivity]]]].
    + split; [lia | split; [exact prime_11 |
        split; [exists 66; reflexivity |
        split; [rewrite <- modpow_correct by lia; reflexivity |
                replace ((727 - 1) / 11)%Z with 66%Z by reflexivity;
                rewrite gcd_pow_sub_one by lia;
                rewrite <- modpow_correct by lia; reflexivity]]]].
  - repeat constructor.
    + simpl. intros [H|[H|[]]]; discriminate.
    + simpl. intros [H|[]]; discriminate.
    + simpl. intros [].
  - simpl. lia.
Qed.

Lemma prime_17449 : prime 17449.
Proof.
  apply (pocklington_sound 17449 727 2).
  - lia.
  - lia.
  - exact prime_727.
  - exists 24. reflexivity.
  - rewrite <- modpow_correct by lia. reflexivity.
  - replace ((17449 - 1) / 727)%Z with 24%Z by reflexivity.
    rewrite gcd_pow_sub_one by lia.
    rewrite <- modpow_correct by lia. reflexivity.
  - lia.
Qed.

Lemma prime_6700417 : prime 6700417.
Proof.
  apply (pocklington_sound 6700417 17449 3).
  - lia.
  - lia.
  - exact prime_17449.
  - exists 384. reflexivity.
  - rewrite <- modpow_correct by lia. reflexivity.
  - replace ((6700417 - 1) / 17449)%Z with 384%Z by reflexivity.
    rewrite gcd_pow_sub_one by lia.
    rewrite <- modpow_correct by lia. reflexivity.
  - lia.
Qed.

Lemma small_divisor_641 : forall m : Z,
  (1 < m)%Z -> (m | 641)%Z -> (m < 641)%Z ->
  exists d : Z, (2 <= d <= 25)%Z /\ (d | 641)%Z.
Proof.
  intros m Hm1 Hmd Hm641.
  destruct (prime_divisor_exists m Hm1) as [r [Hrp Hrd]].
  assert (Hr1 : (1 < r)%Z) by (destruct Hrp as [H1 _]; exact H1).
  assert (Hrd641 : (r | 641)%Z) by (apply (Z.divide_trans _ m _); assumption).
  assert (Hr641 : (r < 641)%Z).
  { pose proof (Z.divide_pos_le r m ltac:(lia) Hrd) as Hle. lia. }
  destruct (Z_le_gt_dec (r * r) 641) as [Hle|Hgt].
  - exists r. refine (conj _ Hrd641). split; [lia | nia].
  - destruct Hrd641 as [s Hs].
    assert (Hs1 : (1 < s)%Z).
    { destruct (Z.eq_dec s 1) as [Heq|Hsne].
      - exfalso. rewrite Heq in Hs. lia.
      - assert (Hs0 : (0 < s)%Z) by nia. lia. }
    assert (Hsr : (s < r)%Z) by nia.
    destruct (prime_divisor_exists s Hs1) as [r1 [Hr1p Hr1d]].
    assert (Hr11 : (1 < r1)%Z) by (destruct Hr1p as [H1 _]; exact H1).
    assert (Hr1d641 : (r1 | 641)%Z).
    { apply (Z.divide_trans _ s _); [exact Hr1d |].
      exists r. rewrite Hs. ring. }
    assert (Hr1sq : (r1 * r1 <= 641)%Z).
    { assert (Hr1s : (r1 <= s)%Z) by (apply Z.divide_pos_le; [lia | exact Hr1d]).
      nia. }
    exists r1. refine (conj _ Hr1d641). split; [lia | nia].
Qed.

Lemma no_small_divisor_641 : forall d : Z,
  (2 <= d <= 25)%Z -> (641 mod d <> 0)%Z.
Proof.
  intros d Hd.
  assert (Hall : forallb (fun k => negb (641 mod (Z.of_nat k) =? 0)%Z) (seq 2 24) = true)
    by reflexivity.
  assert (Hin : In (Z.to_nat d) (seq 2 24)).
  { apply in_seq. lia. }
  rewrite forallb_forall in Hall.
  specialize (Hall (Z.to_nat d) Hin).
  rewrite Z2Nat.id in Hall by lia.
  apply Z.eqb_neq.
  destruct (641 mod d =? 0)%Z eqn:E; [discriminate Hall | reflexivity].
Qed.

Lemma prime_641 : prime 641.
Proof.
  apply prime_intro; [lia|].
  intros n Hn.
  destruct (Z.eq_dec (Z.gcd n 641) 1) as [E|E].
  - apply Zgcd_1_rel_prime. exact E.
  - exfalso.
    assert (Hg1 : (1 < Z.gcd n 641)%Z).
    { pose proof (Z.gcd_nonneg n 641) as Hnn.
      destruct (Z.eq_dec (Z.gcd n 641) 0) as [E0|E0]; [|lia].
      exfalso. pose proof (Z.gcd_divide_r n 641) as Hdr. rewrite E0 in Hdr.
      apply Z.divide_0_l in Hdr. lia. }
    assert (Hg641 : (Z.gcd n 641 | 641)%Z) by apply Z.gcd_divide_r.
    assert (Hgn : (Z.gcd n 641 <= n)%Z).
    { apply Z.divide_pos_le; [lia | apply Z.gcd_divide_l]. }
    destruct (small_divisor_641 (Z.gcd n 641) Hg1 Hg641 ltac:(lia)) as [d [Hd Hdd]].
    pose proof (no_small_divisor_641 d Hd) as Hmod.
    apply (proj2 (Z.mod_divide 641 d ltac:(lia))) in Hdd.
    congruence.
Qed.
