(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* NandPocklington.v — ADR-020 Pocklington Soundness + Production Primes.
   Parent ADR-013. Default exit 1. COMPLETE 2026-12-03 ~01:17 PST.
   Section 1: multiplicative order divisibility (ord_dvd, dvd_q_of_dvd).
   Section 2: general Pocklington soundness (pocklington_core,
   pocklington_sound_gen, pocklington_sound) + binary modpow.
   Section 3: prime_148721, prime_500000003, prime_1000000007,
   production modulus inverse correctness (fp_inv theorems).
   Binary integers (Z) + symbolic modular reduction throughout, as in
   NandFermat.v. FORBIDDEN: assumed primality, unproved certificate
   soundness, native-decide auxiliary axioms, large unary-natural
   evaluation. No sorry, no Admitted, no axioms.
   Verification: coqc 8.18.0 exit 0 (~40s), coqchk exit 0 (~58s,
   Axioms: none), Print Assumptions 39/39 "Closed under the global
   context". SHA3-512 recorded in the correspondence receipt.
   NandFermat.v is preserved byte-identical; this is a new file requiring it. *)

Require Import Bool Lia Arith List Nat.
Require Import ZArith Znumtheory Permutation.
Require Import NandBlackLinalg NandFermat.
Import ListNotations.

(* ---------- multiplicative order: divisibility ---------- *)
(* Exponents are nat; base and modulus are Z.  "[a^n = 1 (mod r)]" means
   [(a ^ Z.of_nat n) mod r = 1].  No primality is needed for the
   order-divisibility lemmas: only the Euclidean division argument. *)

Lemma pow1_add : forall (a r : Z) (m n : nat),
  (1 < r)%Z ->
  (a ^ Z.of_nat m) mod r = 1%Z ->
  (a ^ Z.of_nat n) mod r = 1%Z ->
  (a ^ Z.of_nat (m + n)) mod r = 1%Z.
Proof.
  intros a r m n Hr Hm Hn.
  rewrite Nat2Z.inj_add.
  rewrite Z.pow_add_r by lia.
  rewrite Z.mul_mod by lia.
  rewrite Hm, Hn. rewrite Z.mul_1_l.
  apply Z.mod_1_l. exact Hr.
Qed.

Lemma pow1_pow : forall (a r : Z) (d q : nat),
  (1 < r)%Z ->
  (a ^ Z.of_nat d) mod r = 1%Z ->
  ((a ^ Z.of_nat d) ^ Z.of_nat q) mod r = 1%Z.
Proof.
  intros a r d q Hr Hd. induction q as [|q IH].
  - simpl. apply Z.mod_1_l. exact Hr.
  - rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia.
    rewrite Z.mul_mod by lia. rewrite Hd, IH.
    rewrite Z.mul_1_l. apply Z.mod_1_l. exact Hr.
Qed.

(* The order divides every exponent giving 1, for a minimal exponent d. *)
Lemma pow1_dvd_of_min : forall (a r : Z) (d n : nat),
  (1 < r)%Z ->
  (0 < d)%nat ->
  (a ^ Z.of_nat d) mod r = 1%Z ->
  (forall k : nat, (0 < k < d)%nat -> (a ^ Z.of_nat k) mod r <> 1%Z) ->
  (a ^ Z.of_nat n) mod r = 1%Z ->
  Nat.divide d n.
Proof.
  intros a r d n Hr Hd0 Hd Hmin Hn.
  destruct (Nat.eq_dec d 0) as [->|Hdne]; [lia|].
  pose proof (Nat.div_mod n d Hdne) as Hdiv.
  pose proof (Nat.mod_upper_bound n d Hdne) as Hub.
  assert (He : Z.of_nat n
             = Z.of_nat d * Z.of_nat (n / d) + Z.of_nat (n mod d)).
  { rewrite Hdiv at 1. rewrite Nat2Z.inj_add, Nat2Z.inj_mul. reflexivity. }
  assert (Hsm : (a ^ Z.of_nat (n mod d)) mod r = 1%Z).
  { rewrite He in Hn.
    rewrite Z.pow_add_r in Hn by lia.
    rewrite Z.pow_mul_r in Hn by lia.
    rewrite Z.mul_mod in Hn by lia.
    rewrite (pow1_pow a r d (n / d) Hr Hd) in Hn.
    rewrite Z.mul_1_l in Hn.
    rewrite Z.mod_mod in Hn by lia.
    exact Hn. }
  destruct (Nat.eq_dec (n mod d) 0) as [Hmod0|Hmodne].
  - exists (n / d)%nat.
    assert (Hn0 : (n = d * (n / d))%nat).
    { rewrite Hdiv at 1. rewrite Hmod0. lia. }
    rewrite Hn0 at 1. apply Nat.mul_comm.
  - exfalso.
    assert (Hlt : (0 < n mod d < d)%nat) by (split; [lia | exact Hub]).
    pose proof (Hmin (n mod d)%nat Hlt) as Hne.
    apply Hne. exact Hsm.
Qed.

(* Bounded decidability of "some smaller positive exponent gives 1". *)
Lemma dec_ex_pow1 : forall (a r : Z) (n : nat),
  (exists k : nat, (0 < k < n)%nat /\ (a ^ Z.of_nat k) mod r = 1%Z)
  \/ ~ (exists k : nat, (0 < k < n)%nat /\ (a ^ Z.of_nat k) mod r = 1%Z).
Proof.
  intros a r n. induction n as [|n IH].
  - right. intros [k [[Hk1 Hk2] _]]. lia.
  - destruct IH as [[k [[Hk1 Hk2] Hk3]] | Hnone].
    + left. exists k. split; [split; [exact Hk1 | lia] | exact Hk3].
    + destruct (Z.eq_dec ((a ^ Z.of_nat n) mod r) 1) as [Heq|Hneq].
      * destruct (Nat.eq_dec n 0) as [->|Hn0].
        -- right. intros [k [[Hk1 Hk2] _]]. lia.
        -- left. exists n. split; [split; [lia | lia] | exact Heq].
      * right. intros [k [[Hk1 Hk2] Hk3]].
        destruct (Nat.eq_dec k n) as [->|Hkne].
        -- apply Hneq. exact Hk3.
        -- apply Hnone. exists k. split; [split; [exact Hk1 | lia] | exact Hk3].
Qed.

(* A minimal positive exponent giving 1 exists (strong induction). *)
Lemma ex_min_pow1 : forall (a r : Z) (n : nat),
  (0 < n)%nat -> (a ^ Z.of_nat n) mod r = 1%Z ->
  exists d : nat, (0 < d)%nat /\ (d <= n)%nat
    /\ (a ^ Z.of_nat d) mod r = 1%Z
    /\ (forall k : nat, (0 < k < d)%nat -> (a ^ Z.of_nat k) mod r <> 1%Z).
Proof.
  intros a r n.
  induction n as [n IH] using lt_wf_ind.
  intros Hn0 Hn1.
  destruct (dec_ex_pow1 a r n) as [[k [[Hk1 Hk2] Hk3]] | Hnone].
  - destruct (IH k Hk2 Hk1 Hk3) as [d [Hd0 [Hdle [Hd1 Hdmin]]]].
    exists d. repeat split.
    + exact Hd0.
    + lia.
    + exact Hd1.
    + exact Hdmin.
  - exists n. repeat split.
    + exact Hn0.
    + lia.
    + exact Hn1.
    + intros k Hk Hk1. apply Hnone. exists k. split; [exact Hk | exact Hk1].
Qed.

(* The order: a minimal positive exponent dividing every exponent giving 1. *)
Lemma ord_dvd : forall (a r : Z) (n : nat),
  (1 < r)%Z -> (0 < n)%nat -> (a ^ Z.of_nat n) mod r = 1%Z ->
  exists d : nat, (0 < d)%nat
    /\ (a ^ Z.of_nat d) mod r = 1%Z
    /\ (forall k : nat, (a ^ Z.of_nat k) mod r = 1%Z -> Nat.divide d k).
Proof.
  intros a r n Hr Hn0 Hn1.
  destruct (ex_min_pow1 a r n Hn0 Hn1) as [d [Hd0 [_ [Hd1 Hdmin]]]].
  exists d. split; [exact Hd0 | split; [exact Hd1|]].
  intros k Hk1.
  apply (pow1_dvd_of_min a r d k Hr Hd0 Hd1 Hdmin Hk1).
Qed.

(* For prime q, either q divides d or d is coprime to q (Bezout via d mod q). *)
Lemma prime_dvd_or_coprime : forall (d q : Z),
  prime q -> (0 < d)%Z ->
  (q | d)%Z \/ Zis_gcd d q 1.
Proof.
  intros d q Hprime Hd0.
  destruct Hprime as [Hq1 Hrel].
  destruct (Z.eq_dec (d mod q) 0) as [Hmod0|Hmodne].
  - left. exact (proj1 (Z.mod_divide d q ltac:(lia)) Hmod0).
  - right.
    assert (Hbounds : (1 <= d mod q < q)%Z).
    { destruct (Z.mod_pos_bound d q ltac:(lia)) as [Hlo Hhi]. split; lia. }
    pose proof (Hrel _ Hbounds) as Hrp.
    apply rel_prime_bezout in Hrp. destruct Hrp as [u v Huv].
    apply bezout_rel_prime.
    apply (Bezout_intro d q 1 u (v - u * (d / q))).
    assert (E : u * d + (v - u * (d / q)) * q = u * (d mod q) + v * q).
    { pose proof (Z.div_mod d q ltac:(lia)) as Hdm. rewrite Hdm at 1. ring. }
    rewrite E. exact Huv.
Qed.

(* If d | q*m and d does not divide m, with q prime, then q | d. *)
Lemma dvd_q_of_dvd : forall (d q m : Z),
  prime q -> (0 < d)%Z -> (d | q * m)%Z -> ~ (d | m)%Z -> (q | d)%Z.
Proof.
  intros d q m Hprime Hd0 Hdiv Hnm.
  destruct (prime_dvd_or_coprime d q Hprime Hd0) as [Hqd|Hcop]; [exact Hqd|].
  exfalso. apply Hnm.
  apply rel_prime_bezout in Hcop. destruct Hcop as [u v Huv].
  assert (E0 : (u * d + v * q) * m = m) by (rewrite Huv; ring).
  assert (E1 : u * (d * m) + v * (q * m) = (u * d + v * q) * m) by ring.
  assert (Hdvd : (d | u * (d * m) + v * (q * m))%Z).
  { apply Z.divide_add_r.
    - replace (u * (d * m)) with ((u * m) * d) by ring.
      apply Z.divide_mul_r. apply Z.divide_refl.
    - apply Z.divide_mul_r. exact Hdiv. }
  rewrite E1, E0 in Hdvd. exact Hdvd.
Qed.

Print Assumptions pow1_add.
Print Assumptions pow1_pow.
Print Assumptions pow1_dvd_of_min.
Print Assumptions dec_ex_pow1.
Print Assumptions ex_min_pow1.
Print Assumptions ord_dvd.
Print Assumptions prime_dvd_or_coprime.
Print Assumptions dvd_q_of_dvd.

(* ---------- Section 2: Pocklington soundness (Bot, this chat) ----------
   Built on Section 1's order machinery (ord_dvd, dvd_q_of_dvd, pow1_pow).
   All exponents that can be large are Z; certificates are computed by
   the binary modpow below (Z.pow_mod does not exist in Coq 8.18). *)

(* gcd(a^e - 1, p) depends only on a^e mod p: the route that avoids
   computing the huge power a^e. *)
Lemma gcd_pow_sub_one : forall (a e p : Z),
  (p <> 0)%Z -> Z.gcd (a ^ e - 1) p = Z.gcd ((a ^ e mod p) - 1) p.
Proof.
  intros a e p Hp.
  pose proof (Z.div_mod (a ^ e) p Hp) as Hdm.
  assert (E : a ^ e - 1 = ((a ^ e mod p) - 1) + (a ^ e / p) * p) by lia.
  rewrite E, Z.gcd_comm.
  rewrite (Z.gcd_add_mult_diag_r p ((a ^ e mod p) - 1) (a ^ e / p)).
  apply Z.gcd_comm.
Qed.

(* Reducing mod p then mod r is reducing mod r, when r | p. *)
Lemma mod_divide_mod : forall (a p r : Z),
  (r <> 0)%Z -> (r | p)%Z -> ((a mod p) mod r = a mod r)%Z.
Proof.
  intros a p r Hr Hdiv.
  destruct (Z.eq_dec p 0) as [-> | Hp0].
  - rewrite Zmod_0_r. reflexivity.
  - destruct Hdiv as [k Hk].
    pose proof (Z.div_mod a p Hp0) as Hdm.
    assert (E : a mod r = ((p * (a / p)) mod r + (a mod p) mod r) mod r).
    { rewrite Hdm at 1. rewrite Z.add_mod by exact Hr. reflexivity. }
    assert (Hz : (p * (a / p)) mod r = 0).
    { apply Z.mod_divide; [exact Hr |].
      exists (k * (a / p)). rewrite Hk. ring. }
    rewrite Hz in E. rewrite Z.add_0_l in E.
    rewrite Z.mod_mod in E by exact Hr.
    exact (eq_sym E).
Qed.

(* x = 1 (mod r) implies r | x - 1. *)
Lemma mod_one_sub : forall (x r : Z),
  (r <> 0)%Z -> (x mod r = 1)%Z -> ((x - 1) mod r = 0)%Z.
Proof.
  intros x r Hr H.
  apply (Z.mod_divide (x - 1) r Hr).
  pose proof (Z.div_mod x r Hr) as Hdm.
  exists (x / r). rewrite Z.mul_comm. lia.
Qed.

(* rel_prime is Z.gcd = 1. *)
Lemma rel_prime_gcd : forall a b : Z, rel_prime a b -> Z.gcd a b = 1.
Proof. intros a b H. apply Zgcd_1_rel_prime. exact H. Qed.

(* Coprime divisors multiply. *)
Lemma coprime_mul_dvd : forall (a b n : Z),
  (a | n)%Z -> (b | n)%Z -> Z.gcd a b = 1 -> (a * b | n)%Z.
Proof.
  intros a b n [s Hs] [t Ht] Hg.
  assert (Hbs : (b | s)%Z).
  { apply (Z.gauss b a s).
    - rewrite (Z.mul_comm a s), <- Hs. exists t. exact Ht.
    - rewrite Z.gcd_comm. exact Hg. }
  destruct Hbs as [u Hu].
  exists u. rewrite Hs, Hu. ring.
Qed.

(* Nat divisibility is Z divisibility. *)
Lemma nat_divide_Z : forall (d k : nat),
  Nat.divide d k -> (Z.of_nat d | Z.of_nat k)%Z.
Proof. intros d k [m Hm]. exists (Z.of_nat m). rewrite Hm, Nat2Z.inj_mul. reflexivity. Qed.

(* A divisor of the base divides every positive power (nat exponents). *)
Lemma dvd_pow_nat : forall (r a : Z) (k : nat),
  (r | a)%Z -> (0 < k)%nat -> (r | a ^ Z.of_nat k)%Z.
Proof.
  intros r a k Hr Hk. destruct k as [|k']; [lia|].
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  apply Z.divide_mul_l. exact Hr.
Qed.

(* Fermat's little theorem, Z form (bridge from NandFermat.v's nat form). *)
Lemma fermat_little_Z : forall (r a : Z),
  (2 <= r)%Z -> prime r -> ~ (r | a)%Z ->
  (a ^ (r - 1)) mod r = 1.
Proof.
  intros r a Hr2 Hpr Hna.
  pose proof (fermat_little (Z.to_nat r) a) as HF.
  assert (H2 : (2 <= Z.to_nat r)%nat).
  { apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. exact Hr2. }
  assert (Hpr' : prime (Z.of_nat (Z.to_nat r))).
  { rewrite Z2Nat.id by lia. exact Hpr. }
  assert (Hna' : ~ (Z.of_nat (Z.to_nat r) | a)%Z).
  { rewrite Z2Nat.id by lia. exact Hna. }
  specialize (HF H2 Hpr' Hna').
  rewrite Z2Nat.id in HF by lia.
  assert (He : Z.of_nat (Z.to_nat r - 1) = r - 1).
  { rewrite Nat2Z.inj_sub.
    - rewrite Z2Nat.id by lia. reflexivity.
    - apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. lia. }
  rewrite He in HF. exact HF.
Qed.

(* ---------- binary modular exponentiation ---------- *)

Fixpoint modpow_pos (a : Z) (e : positive) (m : Z) : Z :=
  match e with
  | xH => a mod m
  | xO e' => let h := modpow_pos a e' m in (h * h) mod m
  | xI e' => let h := modpow_pos a e' m in (a * ((h * h) mod m)) mod m
  end.

Definition modpow (a e m : Z) : Z :=
  match e with
  | 0%Z => 1 mod m
  | Zpos p => modpow_pos a p m
  | Zneg _ => 0
  end.

Lemma modpow_pos_correct : forall (a : Z) (e : positive) (m : Z),
  (m <> 0)%Z -> modpow_pos a e m = (a ^ Z.pos e) mod m.
Proof.
  intros a e m Hm. induction e as [p IH|p IH|].
  - (* xI *)
    cbn [modpow_pos].
    rewrite Pos2Z.inj_xI.
    rewrite (Z.pow_add_r a (2 * Z.pos p) 1) by lia.
    rewrite Z.pow_1_r.
    rewrite (Z.mul_comm 2 (Z.pos p)), Z.pow_mul_r by lia.
    rewrite (Z.pow_2_r (a ^ Z.pos p)).
    rewrite IH.
    rewrite (Z.mul_mod a ((a ^ Z.pos p mod m * (a ^ Z.pos p mod m)) mod m) m Hm).
    rewrite (Z.mod_mod (a ^ Z.pos p mod m * (a ^ Z.pos p mod m)) m Hm).
    rewrite (Z.mul_mod ((a ^ Z.pos p) * (a ^ Z.pos p)) a m Hm).
    rewrite (Z.mul_mod (a ^ Z.pos p) (a ^ Z.pos p) m Hm).
    rewrite (Z.mul_comm (a mod m) ((a ^ Z.pos p mod m * (a ^ Z.pos p mod m)) mod m)).
    reflexivity.
  - (* xO *)
    cbn [modpow_pos].
    rewrite Pos2Z.inj_xO, (Z.mul_comm 2 (Z.pos p)), Z.pow_mul_r by lia.
    rewrite IH.
    rewrite (Z.pow_2_r (a ^ Z.pos p)).
    rewrite (Z.mul_mod (a ^ Z.pos p) (a ^ Z.pos p) m Hm).
    reflexivity.
  - (* xH *)
    cbn [modpow_pos]. rewrite Z.pow_1_r. reflexivity.
Qed.

Lemma modpow_correct : forall (a e m : Z),
  (0 <= e)%Z -> (m <> 0)%Z -> modpow a e m = (a ^ e) mod m.
Proof.
  intros a e m He Hm. destruct e as [|p|p].
  - cbn [modpow]. rewrite Z.pow_0_r. reflexivity.
  - apply modpow_pos_correct. exact Hm.
  - lia.
Qed.

(* ---------- prime divisors, products, small factors ---------- *)

(* Bounded decidability of "some divisor in (1, N] divides n". *)
Lemma dec_ex_divisor : forall (n : Z) (N : nat),
  (exists m : Z, (1 < m <= Z.of_nat N)%Z /\ (m | n)%Z)
  \/ ~ (exists m : Z, (1 < m <= Z.of_nat N)%Z /\ (m | n)%Z).
Proof.
  intros n N. induction N as [|N IH].
  - right. intros [m [[Hm1 Hm2] _]]. simpl in Hm2. lia.
  - destruct IH as [[m [Hm Hmd]] | Hnone].
    + left. exists m. split.
      * split; [exact (proj1 Hm) |].
        rewrite Nat2Z.inj_succ. lia.
      * exact Hmd.
    + destruct (Z.eq_dec (n mod Z.of_nat (S N)) 0) as [Hmod|Hmod].
      * destruct (Z.eq_dec (Z.of_nat (S N)) 1) as [Heq|Hne].
        -- right. intros [m [[Hm1 Hm2] Hmd]].
           rewrite Heq in Hm2. lia.
        -- left. exists (Z.of_nat (S N)). split.
           ++ split; [lia | lia].
           ++ apply (proj1 (Z.mod_divide n (Z.of_nat (S N)) ltac:(lia))).
              exact Hmod.
      * right. intros [m [[Hm1 Hm2] Hmd]].
        destruct (Z.eq_dec m (Z.of_nat (S N))) as [->|Hmne].
        -- assert (H0 : n mod Z.of_nat (S N) = 0).
           { rewrite (Z.mod_divide n (Z.of_nat (S N))) by lia. exact Hmd. }
           exact (Hmod H0).
        -- apply Hnone. exists m. split.
           ++ split; [exact Hm1 |].
              rewrite Nat2Z.inj_succ in Hm2. lia.
           ++ exact Hmd.
Qed.

(* Every integer > 1 has a prime divisor (constructive, no axioms). *)
Lemma prime_divisor_exists_nat : forall (N : nat) (n : Z),
  Z.of_nat N = n -> (1 < n)%Z -> exists r, prime r /\ (r | n)%Z.
Proof.
  induction N as [N IH] using lt_wf_ind.
  intros n HN Hn1.
  destruct (dec_ex_divisor n (N - 1)%nat) as [[m [Hm Hmd]] | Hnone].
  - assert (HN1 : Z.of_nat (N - 1)%nat = n - 1).
    { rewrite Nat2Z.inj_sub by lia. rewrite HN. reflexivity. }
    assert (HmN : (Z.to_nat m < N)%nat).
    { apply (proj2 (Nat2Z.inj_lt (Z.to_nat m) N)).
      rewrite Z2Nat.id by lia. rewrite HN. rewrite HN1 in Hm. lia. }
    destruct (IH (Z.to_nat m) HmN m) as [r [Hrp Hrm]].
    + apply Z2Nat.id. lia.
    + lia.
    + exists r. split; [exact Hrp |].
      apply (Z.divide_trans _ m _); [exact Hrm | exact Hmd].
  - exists n. split; [|apply Z.divide_refl].
    apply prime_intro; [exact Hn1 |].
    intros k Hk.
    destruct (Z.eq_dec k 1) as [->|Hk1].
    + apply bezout_rel_prime. apply (Bezout_intro 1 n 1 1 0). reflexivity.
    + assert (Hg : Z.gcd k n = 1).
      { destruct (Z.eq_dec (Z.gcd k n) 1) as [E|E]; [exact E |].
        exfalso. apply Hnone.
        assert (HN1 : Z.of_nat (N - 1)%nat = n - 1).
        { rewrite Nat2Z.inj_sub by lia. rewrite HN. reflexivity. }
        exists (Z.gcd k n). split.
        * split.
          -- pose proof (Z.gcd_nonneg k n) as Hnn.
             pose proof (Z.gcd_divide_r k n) as Hdr.
             destruct (Z.eq_dec (Z.gcd k n) 0) as [E0|E0]; [|lia].
             exfalso. rewrite E0 in Hdr.
             apply Z.divide_0_l in Hdr. lia.
          -- rewrite HN1.
             pose proof (Z.divide_pos_le (Z.gcd k n) k ltac:(lia)
                          (Z.gcd_divide_l k n)) as Hle.
             lia.
        * apply Z.gcd_divide_r. }
      apply Zgcd_1_rel_prime. exact Hg.
Qed.

Lemma prime_divisor_exists : forall (n : Z),
  (1 < n)%Z -> exists r, prime r /\ (r | n)%Z.
Proof.
  intros n Hn1.
  apply (prime_divisor_exists_nat (Z.to_nat n) n).
  - apply Z2Nat.id. lia.
  - exact Hn1.
Qed.

(* A composite has a prime divisor r with r^2 <= p. *)
Lemma composite_small_prime_divisor : forall (p : Z),
  (1 < p)%Z -> ~ prime p ->
  exists r, prime r /\ (r | p)%Z /\ (r * r <= p)%Z.
Proof.
  intros p Hp1 Hnp.
  destruct (prime_divisor_exists p Hp1) as [r0 [Hr0p Hr0d]].
  destruct (Z_le_gt_dec (r0 * r0) p) as [Hle|Hgt].
  - exists r0. split; [exact Hr0p | split; [exact Hr0d | exact Hle]].
  - destruct Hr0d as [s Hs].
    assert (Hr01 : (1 < r0)%Z) by (destruct Hr0p as [H1 _]; exact H1).
    assert (Hs1 : (1 < s)%Z).
    { destruct (Z.eq_dec s 1) as [->|Hsne].
      - exfalso. apply Hnp. rewrite Hs. rewrite Z.mul_1_l. exact Hr0p.
      - assert (Hs0 : (0 < s)%Z) by nia. lia. }
    assert (Hsr : (s < r0)%Z) by nia.
    destruct (prime_divisor_exists s Hs1) as [r1 [Hr1p Hr1d]].
    exists r1. split; [exact Hr1p | split].
    + apply (Z.divide_trans _ s _); [exact Hr1d |].
      exists r0. rewrite Hs. ring.
    + assert (Hr11 : (1 < r1)%Z) by (destruct Hr1p as [H1 _]; exact H1).
      assert (Hr1s : (r1 <= s)%Z).
      { apply Z.divide_pos_le; [lia | exact Hr1d]. }
      nia.
Qed.

(* A proper divisor refutes primality. *)
Lemma not_prime_of_proper_divisor : forall (p r : Z),
  (1 < r)%Z -> (r < p)%Z -> (r | p)%Z -> ~ prime p.
Proof.
  intros p r Hr1 Hrlt Hrd Hp.
  destruct Hp as [Hp1 Hrel].
  assert (Hrp : rel_prime r p) by (apply Hrel; lia).
  apply rel_prime_gcd in Hrp.
  assert (Hrg : (r | Z.gcd r p)%Z).
  { apply Z.gcd_greatest; [apply Z.divide_refl | exact Hrd]. }
  rewrite Hrp in Hrg.
  apply Z.divide_1_r in Hrg. lia.
Qed.

(* A prime dividing a product of primes is one of them. *)
Lemma prime_dvd_prod : forall (a : Z) (qs : list Z),
  prime a ->
  (forall q, In q qs -> prime q) ->
  (a | fold_left Z.mul qs 1)%Z ->
  exists q, In q qs /\ a = q.
Proof.
  intros a qs Hp. induction qs as [|q0 qs IH]; intros Hpr Hdiv.
  - simpl in Hdiv. exfalso.
    apply Z.divide_1_r in Hdiv. destruct Hdiv as [E|E];
    destruct Hp as [H1 _]; lia.
  - cbn [fold_left] in Hdiv. rewrite Z.mul_1_l in Hdiv.
    rewrite fold_left_mul in Hdiv.
    destruct (prime_mult a Hp q0 (fold_left Z.mul qs 1) Hdiv) as [H|H].
    + exists q0. split; [left; reflexivity |].
      apply (prime_div_prime a q0 Hp (Hpr q0 (in_eq q0 qs)) H).
    + destruct (IH (fun q Hq => Hpr q (in_cons q0 q qs Hq)) H) as [q [Hq Heq]].
      exists q. split; [right; exact Hq | exact Heq].
Qed.

(* A product of distinct primes divides n when each factor does. *)
Lemma prod_divides_of_all : forall (qs : list Z) (n : Z),
  NoDup qs ->
  (forall q, In q qs -> prime q) ->
  (forall q, In q qs -> (q | n)%Z) ->
  (fold_left Z.mul qs 1 | n)%Z.
Proof.
  induction qs as [|q0 qs IH]; intros n Hnd Hpr Hdiv.
  - simpl. apply Z.divide_1_l.
  - apply NoDup_cons_iff in Hnd. destruct Hnd as [Hnotin Hnd'].
    cbn [fold_left]. rewrite Z.mul_1_l. rewrite fold_left_mul.
    apply coprime_mul_dvd.
    + apply Hdiv. left. reflexivity.
    + apply IH.
      * exact Hnd'.
      * intros q Hq. apply Hpr. right. exact Hq.
      * intros q Hq. apply Hdiv. right. exact Hq.
    + apply rel_prime_gcd.
      apply prime_rel_prime.
      * apply Hpr. left. reflexivity.
      * intro Hc. apply Hnotin.
        destruct (prime_dvd_prod q0 qs (Hpr q0 (in_eq q0 qs))
                   (fun q Hq => Hpr q (in_cons q0 q qs Hq)) Hc)
          as [q [Hq Heq]].
        rewrite Heq. exact Hq.
Qed.

(* A product of integers > 1 is > 0. *)
Lemma prod_pos : forall (qs : list Z),
  (forall q, In q qs -> (1 < q)%Z) -> (1 <= fold_left Z.mul qs 1)%Z.
Proof.
  induction qs as [|q0 qs IH]; intros Hpr.
  - simpl. lia.
  - cbn [fold_left]. rewrite Z.mul_1_l. rewrite fold_left_mul.
    assert (H1 : (1 < q0)%Z) by (apply Hpr; left; reflexivity).
    assert (H2 : (1 <= fold_left Z.mul qs 1)%Z).
    { apply IH. intros q Hq. apply Hpr. right. exact Hq. }
    nia.
Qed.

(* ---------- Pocklington core + soundness ---------- *)

Lemma pocklington_core : forall (p q a r : Z),
  (2 < p)%Z -> (1 < q)%Z -> prime q ->
  (q | p - 1)%Z ->
  (a ^ (p - 1)) mod p = 1%Z ->
  Z.gcd (a ^ ((p - 1) / q) - 1) p = 1%Z ->
  (r | p)%Z -> (1 < r)%Z -> prime r ->
  (q | r - 1)%Z.
Proof.
  intros p q a r Hp2 Hq1 Hqp Hqdiv Hpow Hgcd Hrp Hr1 Hrp'.
  destruct Hqdiv as [m Hm].
  assert (Hmq : (p - 1) / q = m).
  { rewrite Hm. apply Z.div_mul. lia. }
  assert (Hmne : (a ^ m) mod r <> 1%Z).
  { intro Hc.
    assert (Hdvd : (r | a ^ m - 1)%Z).
    { apply (proj1 (Z.mod_divide (a ^ m - 1) r ltac:(lia))).
      apply mod_one_sub; [lia | exact Hc]. }
    assert (Hg : (r | Z.gcd (a ^ m - 1) p)%Z).
    { apply Z.gcd_greatest; [exact Hdvd | exact Hrp]. }
    rewrite Hmq in Hgcd. rewrite Hgcd in Hg.
    apply Z.divide_1_r in Hg. lia. }
  assert (Hna : ~ (r | a)%Z).
  { intro Hra.
    assert (Hpowr : (a ^ (p - 1)) mod r = 0%Z).
    { apply (proj2 (Z.mod_divide (a ^ (p - 1)) r ltac:(lia))).
      rewrite <- (Z2Nat.id (p - 1)) at 1 by lia.
      apply dvd_pow_nat; [exact Hra | lia]. }
    assert (Hpw1 : (a ^ (p - 1)) mod r = 1%Z).
    { rewrite <- (mod_divide_mod (a ^ (p - 1)) p r); [|lia|exact Hrp].
      rewrite Hpow. apply Z.mod_small. lia. }
    rewrite Hpowr in Hpw1. discriminate. }
  pose proof (fermat_little_Z r a ltac:(lia) Hrp' Hna) as HF.
  assert (Hpowr1 : (a ^ (p - 1)) mod r = 1%Z).
  { rewrite <- (mod_divide_mod (a ^ (p - 1)) p r); [|lia|exact Hrp].
    rewrite Hpow. apply Z.mod_small. lia. }
  assert (Hn0 : (0 < Z.to_nat (p - 1))%nat) by lia.
  assert (HpowN : (a ^ Z.of_nat (Z.to_nat (p - 1))) mod r = 1%Z).
  { rewrite Z2Nat.id by lia. exact Hpowr1. }
  destruct (ord_dvd a r (Z.to_nat (p - 1)) Hr1 Hn0 HpowN)
    as [d [Hd0 [Hd1 Hdiv]]].
  assert (Hdp : (Z.of_nat d | p - 1)%Z).
  { assert (Hdd := Hdiv (Z.to_nat (p - 1)) HpowN).
    apply nat_divide_Z in Hdd. rewrite Z2Nat.id in Hdd by lia. exact Hdd. }
  assert (Hdr : (Z.of_nat d | r - 1)%Z).
  { assert (HFN : (a ^ Z.of_nat (Z.to_nat (r - 1))) mod r = 1%Z).
    { rewrite Z2Nat.id by lia. exact HF. }
    assert (Hdd := Hdiv (Z.to_nat (r - 1)) HFN).
    apply nat_divide_Z in Hdd. rewrite Z2Nat.id in Hdd by lia. exact Hdd. }
  assert (Hqd : (q | Z.of_nat d)%Z).
  { apply (dvd_q_of_dvd (Z.of_nat d) q m Hqp).
    - lia.
    - rewrite Z.mul_comm, <- Hm. exact Hdp.
    - intro Hdm.
      assert (Hmpos : (0 < m)%Z) by nia.
      assert (Hnd : Nat.divide d (Z.to_nat m)).
      { destruct Hdm as [k Hk].
        assert (Hk0 : (0 <= k)%Z) by nia.
        exists (Z.to_nat k).
        apply Nat2Z.inj.
        rewrite Z2Nat.id by lia. rewrite Nat2Z.inj_mul.
        rewrite Z2Nat.id by lia. lia. }
      assert (Ham1 : (a ^ m) mod r = 1%Z).
      { rewrite <- (Z2Nat.id m) at 1 by lia.
        destruct Hnd as [k' Hk'].
        rewrite Hk', (Nat.mul_comm k' d), Nat2Z.inj_mul, Z.pow_mul_r by lia.
        apply pow1_pow; [exact Hr1 | exact Hd1]. }
      apply Hmne. exact Ham1. }
  apply (Z.divide_trans _ (Z.of_nat d) _); [exact Hqd | exact Hdr].
Qed.

Lemma pocklington_sound_gen : forall (p : Z) (qs : list Z) (wit : Z -> Z),
  (2 < p)%Z ->
  (forall q, In q qs -> (1 < q)%Z /\ prime q /\ (q | p - 1)%Z
                       /\ ((wit q) ^ (p - 1)) mod p = 1%Z
                       /\ Z.gcd ((wit q) ^ ((p - 1) / q) - 1) p = 1%Z) ->
  NoDup qs ->
  (p < fold_left Z.mul qs 1 * fold_left Z.mul qs 1)%Z ->
  prime p.
Proof.
  intros p qs wit Hp2 Hwit Hnd HF2.
  apply prime_intro; [lia|].
  intros n Hn.
  destruct (Z.eq_dec (Z.gcd n p) 1) as [Hg|Hg].
  - apply Zgcd_1_rel_prime. exact Hg.
  - exfalso.
    assert (Hg1 : (1 < Z.gcd n p)%Z).
    { pose proof (Z.gcd_nonneg n p) as Hnn.
      destruct (Z.eq_dec (Z.gcd n p) 0) as [E0|E0]; [|lia].
      exfalso.
      pose proof (Z.gcd_divide_r n p) as Hdr. rewrite E0 in Hdr.
      apply Z.divide_0_l in Hdr. lia. }
    destruct (prime_divisor_exists (Z.gcd n p) Hg1) as [r [Hrp Hrd]].
    assert (Hrp_p : (r | p)%Z).
    { apply (Z.divide_trans _ (Z.gcd n p) _); [exact Hrd | apply Z.gcd_divide_r]. }
    assert (Hr1 : (1 < r)%Z) by (destruct Hrp as [H1 _]; exact H1).
    assert (Hrlt : (r < p)%Z).
    { destruct (Z.eq_dec r p) as [->|Hne].
      - exfalso.
        assert (Hrn : (p | n)%Z).
        { apply (Z.divide_trans _ (Z.gcd n p) _); [exact Hrd | apply Z.gcd_divide_l]. }
        pose proof (Z.divide_pos_le p n ltac:(lia) Hrn) as Hle.
        destruct Hn as [Hn1 Hn2]. lia.
      - destruct Hrp_p as [k Hk].
        assert (Hk1 : (1 <= k)%Z).
        { destruct (Z_le_gt_dec k 0) as [Hk0|Hk0]; [|lia].
          exfalso.
          assert (Hle : (k * r <= 0)%Z) by nia.
          lia. }
        assert (Hkne : k <> 1%Z).
        { intro E. subst k. rewrite Z.mul_1_l in Hk. apply Hne. exact (eq_sym Hk). }
        assert (Hk2 : (2 <= k)%Z) by lia.
        assert (Hpr2 : (2 * r <= p)%Z).
        { rewrite Hk. apply Z.mul_le_mono_pos_r; lia. }
        lia. }
    assert (Hall : forall q, In q qs -> (q | r - 1)%Z).
    { intros q Hq. destruct (Hwit q Hq) as [Hq1 [Hqp [Hqdiv [Hpow Hgcd]]]].
      apply (pocklington_core p q (wit q) r Hp2 Hq1 Hqp Hqdiv Hpow Hgcd Hrp_p Hr1 Hrp). }
    assert (HFdvd : (fold_left Z.mul qs 1 | r - 1)%Z).
    { apply prod_divides_of_all.
      - exact Hnd.
      - intros q Hq. destruct (Hwit q Hq) as [_ [Hqp _]]. exact Hqp.
      - intros q Hq. apply Hall. exact Hq. }
    assert (HFpos : (0 < fold_left Z.mul qs 1)%Z).
    { pose proof (prod_pos qs) as Hp1.
      assert (Hpr : forall q, In q qs -> (1 < q)%Z).
      { intros q Hq. destruct (Hwit q Hq) as [Hq1 _]. exact Hq1. }
      specialize (Hp1 Hpr). lia. }
    assert (HrF : (fold_left Z.mul qs 1 < r)%Z).
    { assert (Hle : (fold_left Z.mul qs 1 <= r - 1)%Z).
      { destruct HFdvd as [k Hk].
        assert (Hk1 : (1 <= k)%Z) by nia.
        nia. }
      lia. }
    assert (Hnp : ~ prime p).
    { apply (not_prime_of_proper_divisor p r Hr1 Hrlt Hrp_p). }
    destruct (composite_small_prime_divisor p ltac:(lia) Hnp)
      as [r0 [Hr0p [Hr0d Hr0sq]]].
    assert (Hr0F : (fold_left Z.mul qs 1 < r0)%Z).
    { assert (Hall0 : forall q, In q qs -> (q | r0 - 1)%Z).
      { intros q Hq. destruct (Hwit q Hq) as [Hq1 [Hqp [Hqdiv [Hpow Hgcd]]]].
        apply (pocklington_core p q (wit q) r0 Hp2 Hq1 Hqp Hqdiv Hpow Hgcd Hr0d).
        - destruct Hr0p as [H1 _]. exact H1.
        - exact Hr0p. }
      assert (HFdvd0 : (fold_left Z.mul qs 1 | r0 - 1)%Z).
      { apply prod_divides_of_all.
        - exact Hnd.
        - intros q Hq. destruct (Hwit q Hq) as [_ [Hqp _]]. exact Hqp.
        - intros q Hq. apply Hall0. exact Hq. }
      assert (Hr01 : (1 < r0)%Z) by (destruct Hr0p as [H1 _]; exact H1).
      assert (Hle : (fold_left Z.mul qs 1 <= r0 - 1)%Z).
      { destruct HFdvd0 as [k Hk].
        assert (Hk1 : (1 <= k)%Z) by nia.
        nia. }
      destruct Hr0p as [H1 _]. lia. }
    nia.
Qed.

Lemma pocklington_sound : forall (p q a : Z),
  (2 < p)%Z -> (1 < q)%Z -> prime q -> (q | p - 1)%Z ->
  (a ^ (p - 1)) mod p = 1%Z ->
  Z.gcd (a ^ ((p - 1) / q) - 1) p = 1%Z ->
  (p < q * q)%Z -> prime p.
Proof.
  intros p q a Hp2 Hq1 Hqp Hqdiv Hpow Hgcd HF2.
  apply (pocklington_sound_gen p [q] (fun _ => a)).
  - exact Hp2.
  - intros q0 Hq0. simpl in Hq0. destruct Hq0 as [Heq|[]].
    subst q0.
    split; [exact Hq1 | split; [exact Hqp | split; [exact Hqdiv |
      split; [exact Hpow | exact Hgcd]]]].
  - constructor; [intros [] | constructor].
  - cbn [fold_left]. rewrite Z.mul_1_l. exact HF2.
Qed.

(* ---------- Section 3: production primes + production inverse ---------- *)

Lemma prime_2 : prime 2.
Proof.
  apply prime_intro; [lia|].
  intros n [H1 H2].
  assert (n = 1%Z) by lia. subst n.
  apply bezout_rel_prime. apply (Bezout_intro 1 2 1 1 0). reflexivity.
Qed.

Lemma prime_5 : prime 5.
Proof.
  apply prime_intro; [lia|].
  intros n [H1 H2].
  destruct (Z.eq_dec n 1) as [->|Hne1].
  - apply bezout_rel_prime. apply (Bezout_intro 1 5 1 1 0). reflexivity.
  - destruct (Z.eq_dec n 2) as [->|Hne2].
    + apply bezout_rel_prime. apply (Bezout_intro 2 5 1 3 (-1)). reflexivity.
    + destruct (Z.eq_dec n 3) as [->|Hne3].
      * apply bezout_rel_prime. apply (Bezout_intro 3 5 1 2 (-1)). reflexivity.
      * assert (n = 4%Z) by lia. subst n.
        apply bezout_rel_prime. apply (Bezout_intro 4 5 1 4 (-3)). reflexivity.
Qed.

Lemma prime_11 : prime 11.
Proof.
  apply (pocklington_sound 11 5 2).
  - lia.
  - lia.
  - exact prime_5.
  - exists 2. reflexivity.
  - reflexivity.
  - reflexivity.
  - lia.
Qed.

Lemma prime_13 : prime 13.
Proof.
  apply (pocklington_sound_gen 13 [2;3] (fun _ => 2)).
  - lia.
  - intros q Hq. simpl in Hq. destruct Hq as [Heq|[Heq|[]]]; subst q.
    + split; [lia | split; [exact prime_2 |
        split; [exists 6; reflexivity |
        split; [reflexivity | reflexivity]]]].
    + split; [lia | split; [exact prime_3 |
        split; [exists 4; reflexivity |
        split; [reflexivity | reflexivity]]]].
  - repeat constructor.
    + simpl. intros [H|[]]; discriminate.
    + simpl. intros [].
  - simpl. lia.
Qed.

(* Witness map for 148721 (found by find_witnesses.c): q=2 -> 3, q=13 -> 3,
   otherwise 2. *)
Definition wit148721 (q : Z) : Z :=
  if Z.eq_dec q 2 then 3 else if Z.eq_dec q 13 then 3 else 2.

Lemma prime_148721 : prime 148721.
Proof.
  apply (pocklington_sound_gen 148721 [2;5;11;13] wit148721).
  - lia.
  - intros q Hq. simpl in Hq.
    destruct Hq as [Heq|[Heq|[Heq|[Heq|[]]]]]; subst q.
    + split; [lia | split; [exact prime_2 |
        split; [exists 74360; reflexivity |
        split; [rewrite <- modpow_correct by lia; reflexivity |
                replace ((148721 - 1) / 2)%Z with 74360%Z by reflexivity;
                rewrite gcd_pow_sub_one by lia;
                rewrite <- modpow_correct by lia; reflexivity]]]].
    + split; [lia | split; [exact prime_5 |
        split; [exists 29744; reflexivity |
        split; [rewrite <- modpow_correct by lia; reflexivity |
                replace ((148721 - 1) / 5)%Z with 29744%Z by reflexivity;
                rewrite gcd_pow_sub_one by lia;
                rewrite <- modpow_correct by lia; reflexivity]]]].
    + split; [lia | split; [exact prime_11 |
        split; [exists 13520; reflexivity |
        split; [rewrite <- modpow_correct by lia; reflexivity |
                replace ((148721 - 1) / 11)%Z with 13520%Z by reflexivity;
                rewrite gcd_pow_sub_one by lia;
                rewrite <- modpow_correct by lia; reflexivity]]]].
    + split; [lia | split; [exact prime_13 |
        split; [exists 11440; reflexivity |
        split; [rewrite <- modpow_correct by lia; reflexivity |
                replace ((148721 - 1) / 13)%Z with 11440%Z by reflexivity;
                rewrite gcd_pow_sub_one by lia;
                rewrite <- modpow_correct by lia; reflexivity]]]].
  - repeat constructor.
    + simpl. intros [H|[H|[H|[]]]]; discriminate.
    + simpl. intros [H|[H|[]]]; discriminate.
    + simpl. intros [H|[]]; discriminate.
    + simpl. intros [].
  - simpl. lia.
Qed.

Lemma prime_500000003 : prime 500000003.
Proof.
  apply (pocklington_sound 500000003 148721 2).
  - lia.
  - lia.
  - exact prime_148721.
  - exists 3362. reflexivity.
  - rewrite <- modpow_correct by lia. reflexivity.
  - replace ((500000003 - 1) / 148721)%Z with 3362%Z by reflexivity.
    rewrite gcd_pow_sub_one by lia.
    rewrite <- modpow_correct by lia. reflexivity.
  - lia.
Qed.

Lemma prime_1000000007 : prime 1000000007.
Proof.
  apply (pocklington_sound 1000000007 500000003 2).
  - lia.
  - lia.
  - exact prime_500000003.
  - exists 2. reflexivity.
  - rewrite <- modpow_correct by lia. reflexivity.
  - reflexivity.
  - lia.
Qed.

(* Production modulus inverse correctness. The modulus is stated as
   Z.to_nat of the Z literal: large nat literals parse as folded
   of_num_uint applications and lia fails on them, while the Z.to_nat
   form is exact (same number by Z2Nat.id). *)
Lemma fp_inv_148721 : forall a : nat,
  ~ (148721 | Z.of_nat a)%Z ->
  fp_mul (fp_inv a (Z.to_nat 148721)) a (Z.to_nat 148721) = 1%nat.
Proof.
  intros a Hna.
  apply fp_inv_correct_unconditional.
  - apply (proj2 (Nat2Z.inj_le 2 (Z.to_nat 148721))).
    rewrite Z2Nat.id by lia. lia.
  - rewrite Z2Nat.id by lia. exact prime_148721.
  - rewrite Z2Nat.id by lia. exact Hna.
Qed.

Lemma fp_inv_500000003 : forall a : nat,
  ~ (500000003 | Z.of_nat a)%Z ->
  fp_mul (fp_inv a (Z.to_nat 500000003)) a (Z.to_nat 500000003) = 1%nat.
Proof.
  intros a Hna.
  apply fp_inv_correct_unconditional.
  - apply (proj2 (Nat2Z.inj_le 2 (Z.to_nat 500000003))).
    rewrite Z2Nat.id by lia. lia.
  - rewrite Z2Nat.id by lia. exact prime_500000003.
  - rewrite Z2Nat.id by lia. exact Hna.
Qed.

Lemma fp_inv_1000000007 : forall a : nat,
  ~ (1000000007 | Z.of_nat a)%Z ->
  fp_mul (fp_inv a (Z.to_nat 1000000007)) a (Z.to_nat 1000000007) = 1%nat.
Proof.
  intros a Hna.
  apply fp_inv_correct_unconditional.
  - apply (proj2 (Nat2Z.inj_le 2 (Z.to_nat 1000000007))).
    rewrite Z2Nat.id by lia. lia.
  - rewrite Z2Nat.id by lia. exact prime_1000000007.
  - rewrite Z2Nat.id by lia. exact Hna.
Qed.

Print Assumptions gcd_pow_sub_one.
Print Assumptions mod_divide_mod.
Print Assumptions mod_one_sub.
Print Assumptions rel_prime_gcd.
Print Assumptions coprime_mul_dvd.
Print Assumptions nat_divide_Z.
Print Assumptions dvd_pow_nat.
Print Assumptions fermat_little_Z.
Print Assumptions modpow_pos_correct.
Print Assumptions modpow_correct.
Print Assumptions dec_ex_divisor.
Print Assumptions prime_divisor_exists_nat.
Print Assumptions prime_divisor_exists.
Print Assumptions composite_small_prime_divisor.
Print Assumptions not_prime_of_proper_divisor.
Print Assumptions prime_dvd_prod.
Print Assumptions prod_divides_of_all.
Print Assumptions prod_pos.
Print Assumptions pocklington_core.
Print Assumptions pocklington_sound_gen.
Print Assumptions pocklington_sound.
Print Assumptions prime_2.
Print Assumptions prime_5.
Print Assumptions prime_11.
Print Assumptions prime_13.
Print Assumptions prime_148721.
Print Assumptions prime_500000003.
Print Assumptions prime_1000000007.
Print Assumptions fp_inv_148721.
Print Assumptions fp_inv_500000003.
Print Assumptions fp_inv_1000000007.
