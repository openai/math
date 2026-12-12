module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Finset.NatDivisors
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Chebyshev

/-!
# Arithmetic inputs for divisor estimates

* Counting divisors; control of moments via small divisors
* Squarefree products
* Elementary Mertens bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.KT

open Finset Real

theorem sum_cover {α β : Type*} {s : Finset α} {t : Finset β}
    {f : α → ℝ} {g : β → ℝ} (proj : β → α)
    (nn : ∀ b ∈ t, 0 ≤ g b)
    (h : ∀ a ∈ s, ∃ b ∈ t, proj b = a ∧ f a ≤ g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  refine le_trans ?_ (sum_fiberwise_le_sum_of_sum_fiber_nonneg (g := proj) (t := s)
    fun _ _ => sum_nonneg fun _ hb => nn _ (mem_filter.mp hb).1)
  apply sum_le_sum
  intro a ha
  obtain ⟨b,hb,hb',le⟩ := h a ha
  exact le.trans (single_le_sum (fun _ hb => nn _ (mem_filter.mp hb).1)
    (mem_filter.mpr ⟨hb,hb'⟩))

variable {x y : ℝ} {m n d a b p : ℕ}

/-- Positive integers up to a real endpoint. -/
def upto (x : ℝ) : Finset ℕ := Icc 1 ⌊x⌋₊

@[simp] theorem mem_upto : n ∈ upto x ↔ n ≠ 0 ∧ n ≤ x := by
  rw [upto, mem_Icc, Nat.one_le_iff_ne_zero]
  exact and_congr_right Nat.le_floor_iff'

@[simp] theorem card_upto (x : ℝ) : #(upto x) = ⌊x⌋₊ := by simp [upto]

theorem upto_mono : Monotone upto :=
  fun _ _ h _ hm => mem_upto.mpr ⟨(mem_upto.mp hm).1, (mem_upto.mp hm).2.trans h⟩

theorem upto_dvd (hn : n ∈ upto x) (hd : d ∣ n) : d ∈ upto x := by
  obtain ⟨hn,h⟩ := mem_upto.mp hn
  exact mem_upto.mpr ⟨ne_zero_of_dvd_ne_zero hn hd,
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)).trans h⟩

theorem card_upto_dvd (x : ℝ) (hd : d ≠ 0) :
    #{n ∈ upto x | d ∣ n} = ⌊x/d⌋₊ := by
  rw [← card_upto]
  have hd' : 0 < (d:ℝ) := by positivity
  have iff (m : ℕ) : d*m ∈ upto x ↔ m ∈ upto (x/d) := by
    simp [hd, le_div_iff₀' hd']
  symm
  refine card_bij (fun m _ => d*m)
    (fun m hm => mem_filter.mpr ⟨(iff m).mpr hm, dvd_mul_right ..⟩)
    (fun _ _ _ _ => mul_left_cancel₀ hd) ?_
  intro n hn
  obtain ⟨hn, m, rfl⟩ := mem_filter.mp hn
  exact ⟨m, (iff m).mp hn, rfl⟩

theorem harmonic_lower (hx : 0 ≤ x) :
    log x ≤ ∑ n ∈ upto x, (n:ℝ)⁻¹ := by
  simpa [upto, harmonic_eq_sum_Icc] using log_le_harmonic_floor x hx

theorem harmonic_upper (hx : 1 ≤ x) :
    ∑ n ∈ upto x, (n:ℝ)⁻¹ ≤ 1 + log x := by
  simpa [upto, harmonic_eq_sum_Icc] using harmonic_floor_le_one_add_log x hx

theorem harmonic_interval {s : Finset ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (h : ∀ n ∈ s, x ≤ n ∧ n ≤ y) :
    ∑ n ∈ s, (n:ℝ)⁻¹ ≤ 1 + log (2*y/x) := by
  by_cases hs : s.Nonempty
  · have sx : s ⊆ upto y := fun n hn =>
      mem_upto.mpr ⟨(Nat.cast_pos.mp (hx.trans_le (h n hn).1)).ne', (h n hn).2⟩
    have hy : 1 ≤ y := by
      obtain ⟨n,hn⟩ := hs
      obtain ⟨hn,h'⟩ := mem_upto.mp (sx hn)
      exact (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)).trans h'
    have disj : Disjoint s (upto (x/2)) := disjoint_left.mpr fun n hn hx' =>
      not_le.mpr (half_lt_self hx) ((h n hn).1.trans (mem_upto.mp hx').2)
    have ss : s ∪ upto (x/2) ⊆ upto y :=
      union_subset sx (upto_mono ((half_lt_self hx).le.trans hxy))
    have le := (sum_le_sum_of_subset_of_nonneg ss (by intros; positivity)).trans
      (harmonic_upper hy)
    rw [sum_union disj] at le
    rw [show 2*y/x = y/(x/2) by ring, log_div (by positivity) (by positivity)]
    linarith [harmonic_lower (half_pos hx).le]
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    exact add_nonneg zero_le_one (log_nonneg ((le_div_iff₀ hx).mpr (by linarith)))

/-! ## Divisor count -/

/-- The divisor function, real-valued. -/
abbrev tau (n : ℕ) : ℝ := #n.divisors

theorem tau_ge (hn : n ≠ 0) : 1 ≤ tau n :=
  Nat.one_le_cast.mpr (card_pos.mpr ⟨_, Nat.one_mem_divisors.mpr hn⟩)

theorem tau_mul (a b : ℕ) : tau (a*b) ≤ tau a * tau b := by
  simp only [tau, Nat.divisors_mul, ← Nat.cast_mul, Nat.cast_le]
  exact card_mul_le

@[simp] theorem tau_one : tau 1 = 1 := by simp [tau]

theorem tau_prime (hp : p.Prime) : tau p = 2 := by
  simp [tau, hp.divisors, hp.ne_one.symm]

/-- All divisor moments are summable with reciprocal-*square* weights. -/
theorem tau_moment (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, ∑ n ∈ upto x, tau n ^ k / (n:ℝ)^2 ≤ C := by
  induction k with
  | zero =>
    simp only [pow_zero]
    have h := summable_one_div_nat_pow.mpr (show 1 < 2 by decide)
    exact ⟨_, fun x => h.sum_le_tsum _ (by intros; positivity)⟩
  | succ k ih =>
    obtain ⟨C,h⟩ := ih
    let w (n : ℕ) := tau n ^ k / (n:ℝ)^2
    have nn (n) : 0 ≤ w n := by unfold w; positivity
    refine ⟨C^2, fun x => le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun n _ => nn n) (h x) 2)⟩
    have eq (n : ℕ) : tau n ^ (k+1) / (n:ℝ)^2 = ∑ _d ∈ n.divisors, w n := by
      rw [sum_const, nsmul_eq_mul, pow_succ', mul_div_assoc]
    simp_rw [eq]
    rw [sum_sigma', pow_two, sum_mul_sum, ← sum_product']
    apply sum_cover (fun z => ⟨z.1*z.2,z.1⟩)
      (fun _ _ => mul_nonneg (nn _) (nn _))
    rintro ⟨n,a⟩ hna
    obtain ⟨hn,ha⟩ := mem_sigma.mp hna
    dsimp at hn ha
    obtain ⟨b,rfl⟩ := (Nat.mem_divisors.mp ha).1
    refine ⟨(a,b), mem_product.mpr
      ⟨upto_dvd hn (dvd_mul_right ..), upto_dvd hn (dvd_mul_left ..)⟩,
      rfl, ?_⟩
    change w (a*b) ≤ w a * w b
    unfold w
    rw [div_mul_div_comm, ← mul_pow, Nat.cast_mul, mul_pow (a:ℝ)]
    gcongr
    exact tau_mul a b

theorem tau_pow_bound (k : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → tau n ^ k ≤ C * (n:ℝ)^2 := by
  obtain ⟨C,h⟩ := tau_moment k
  refine ⟨C, fun n hn => (div_le_iff₀ (by positivity)).mp (le_trans ?_ (h n))⟩
  exact single_le_sum (f := fun n => tau n ^ k / (n:ℝ)^2) (by intros; positivity) (mem_upto.mpr ⟨hn,le_rfl⟩)

private theorem split_high (hx : 1 ≤ x) (h : x < n) :
    ∃ d p b : ℕ, n = d*p*b ∧ d ≤ x ∧ p.Prime ∧ x < (d:ℝ)*p := by
  obtain ⟨d,hdf,hm⟩ := exists_max_image {d ∈ upto x | d ∣ n} id ⟨1,by simp [hx]⟩
  obtain ⟨hd,m,rfl⟩ := mem_filter.mp hdf
  obtain ⟨hne,hd⟩ := mem_upto.mp hd
  obtain ⟨p,hp,b,rfl⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 from by
    rintro rfl; rw [mul_one] at h; exact h.not_ge hd)
  refine ⟨d,p,b,(mul_assoc ..).symm,hd,hp,?_⟩
  by_contra! he
  exact (lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hne) hp.one_lt).not_ge
    (hm (d*p) (mem_filter.mpr ⟨mem_upto.mpr
      ⟨mul_ne_zero hne hp.ne_zero, by simpa using he⟩,
      mul_dvd_mul_left _ (dvd_mul_right ..)⟩))

/-- A divisor with high divisor count, but small enough to stay within a level
of distribution. -/
theorem small_divisor (hx : 1 ≤ x) {k : ℕ} (hn : n ≠ 0) (h : n ≤ x ^ k) :
    ∃ d : ℕ, d ∣ n ∧ d ≤ x ∧ tau n ≤ (2 * tau d) ^ k := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero, Nat.cast_le_one] at h
    obtain rfl : n = 1 := by omega
    exact ⟨1, dvd_rfl, by simpa, by simp⟩
  | succ k ih =>
    rcases le_or_gt (n:ℝ) x with hnx|hnx
    · exact ⟨n,dvd_rfl,hnx,
        le_trans (by linarith [tau_ge hn])
        (le_self_pow₀ (by linarith [tau_ge hn]) (Nat.succ_ne_zero k))⟩
    obtain ⟨d,p,b,rfl,hd,hp,hi⟩ := split_high hx hnx
    have hb : b ≤ x ^ k := by
      apply (mul_le_mul_iff_right₀ (by positivity : 0 < x)).mp
      refine (mul_le_mul_of_nonneg_right hi.le (by positivity : 0 ≤ (b:ℝ))).trans ?_
      simpa [pow_succ'] using h
    obtain ⟨e,heb,he,hh⟩ := ih (right_ne_zero_of_mul hn) hb
    have hle : tau (d*p) ≤ 2 * tau d := by
      rw [mul_comm 2, ← tau_prime hp]
      exact tau_mul ..
    have bound := (tau_mul (d*p) b).trans (mul_le_mul hle hh (by positivity) (by positivity))
    rcases le_total (tau d) (tau e) with ht|ht
    · exact ⟨e,heb.trans (dvd_mul_left ..),he,bound.trans (by rw [pow_succ']; gcongr)⟩
    · exact ⟨d,(dvd_mul_right ..).trans (dvd_mul_right ..),hd,
        bound.trans (by rw [pow_succ']; gcongr)⟩

/-! ## Squarefree products -/

def PrimeSet (s : Finset ℕ) : Prop := ∀ p ∈ s, p.Prime

variable {s t : Finset ℕ}

theorem PrimeSet.sub (hs : PrimeSet s) (h : t ⊆ s) : PrimeSet t :=
  fun _ hp => hs _ (h hp)

theorem PrimeSet.ins (hs : PrimeSet s) (hp : p.Prime) : PrimeSet (insert p s) := by
  simpa [PrimeSet] using And.intro hp hs

theorem factors (n : ℕ) : PrimeSet n.primeFactors :=
  fun _ hp => (Nat.mem_primeFactors.mp hp).1

/-- Integer corresponding to a subset of primes. -/
def num (s : Finset ℕ) := ∏ p ∈ s, p

@[simp] theorem num_empty : num ∅ = 1 := prod_empty

theorem num_insert (h : p ∉ s) : num (insert p s) = p * num s :=
  prod_insert h

theorem num_dvd_num (h : s ⊆ t) : num s ∣ num t :=
  prod_dvd_prod_of_subset _ _ _ h

theorem PrimeSet.num_ne (hs : PrimeSet s) : num s ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hp => (hs _ hp).ne_zero

theorem PrimeSet.factors_num (hs : PrimeSet s) : (num s).primeFactors = s :=
  Nat.primeFactors_prod hs

theorem PrimeSet.num_dvd_iff (hs : PrimeSet s) (hn : n ≠ 0) :
    num s ∣ n ↔ s ⊆ n.primeFactors := by
  rw [← hs.factors_num]
  exact Nat.prod_primeFactors_dvd_iff hn

theorem PrimeSet.num_inj (hs : PrimeSet s) : Set.InjOn num s.powerset :=
  Set.LeftInvOn.injOn (f₁' := Nat.primeFactors)
    (fun _ ht => (hs.sub (mem_powerset.mp ht)).factors_num)

theorem PrimeSet.divisors_num (hs : PrimeSet s) :
    (num s).divisors = s.powerset.image num := by
  have bound : tau (num s) ≤ 2^#s := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [num_insert hp, card_insert_of_notMem hp, pow_succ']
      apply (tau_mul ..).trans
      rw [tau_prime (hs p (mem_insert_self ..))]
      gcongr
      exact ih (hs.sub (subset_insert ..))
  symm
  apply eq_of_subset_of_card_le
  · intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨num_dvd_num (mem_powerset.mp ht), hs.num_ne⟩
  · rw [card_image_of_injOn hs.num_inj, card_powerset]
    unfold tau at bound
    exact_mod_cast bound

theorem PrimeSet.tau_num (hs : PrimeSet s) : tau (num s) = 2^#s := by
  rw [tau, hs.divisors_num, card_image_of_injOn hs.num_inj, card_powerset]
  norm_cast

/-- Square part (root) of an integer. -/
def squareRoot (n : ℕ) : ℕ := (exists_sq_mul_squarefree n).choose

theorem squareRoot_spec (n : ℕ) :
    ∃ a : ℕ, squareRoot n ^ 2 * a = n ∧ Squarefree a :=
  (exists_sq_mul_squarefree n).choose_spec

theorem sq_squareRoot_dvd (n : ℕ) : squareRoot n ^ 2 ∣ n := by
  obtain ⟨a,ha,_⟩ := squareRoot_spec n
  exact ⟨a,ha.symm⟩

theorem squareRoot_dvd (n : ℕ) : squareRoot n ∣ n :=
  (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (sq_squareRoot_dvd n)

theorem exists_num (hn : n ≠ 0) :
    ∃ s ⊆ n.primeFactors, squareRoot n ^ 2 * num s = n := by
  obtain ⟨a,he,hs⟩ := squareRoot_spec n
  refine ⟨a.primeFactors, Nat.primeFactors_mono ⟨_,(Eq.trans (mul_comm ..) he).symm⟩ hn, ?_⟩
  rwa [num, Nat.prod_primeFactors_of_squarefree hs]

theorem dvd_root_num (hn : n ≠ 0) : n ∣ squareRoot n ^ 2 * num n.primeFactors := by
  obtain ⟨s,hs,h⟩ := exists_num hn
  exact (dvd_of_eq h.symm).trans (mul_dvd_mul_left _ (num_dvd_num hs))

/-- Primes up to a real cutoff. -/
def primes (x : ℝ) : Finset ℕ := Nat.primesLE ⌊x⌋₊

@[simp] theorem mem_primes : p ∈ primes x ↔ p.Prime ∧ p ≤ x := by
  rw [primes, Nat.mem_primesLE, and_comm]
  exact and_congr_right fun hp => Nat.le_floor_iff' hp.ne_zero

theorem primes_primeSet (x : ℝ) : PrimeSet (primes x) :=
  fun _ hp => (mem_primes.mp hp).1

theorem primes_mono : Monotone primes :=
  fun _ _ h _ hp => mem_primes.mpr
    ⟨(mem_primes.mp hp).1, (mem_primes.mp hp).2.trans h⟩

theorem factors_subset (h : n ≤ x) : n.primeFactors ⊆ primes x := by
  intro p hp
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  exact mem_primes.mpr ⟨hp,
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)).trans h⟩

/-! ## Mertens bounds

The product of `1+1/p` for primes up to x has order log x.
-/

def euler (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 + (p:ℝ)⁻¹)

@[simp] theorem euler_empty : euler ∅ = 1 := prod_empty

theorem one_le_euler (s : Finset ℕ) : 1 ≤ euler s :=
  one_le_prod₀ fun _ _ => by simp

theorem euler_mono : Monotone euler :=
  fun _ _ h => prod_le_prod_of_subset_of_one_le₀ h (by intros; positivity) (by simp)

theorem euler_sdiff (h : t ⊆ s) : euler (s \ t) * euler t = euler s :=
  prod_sdiff h

theorem euler_eq (s : Finset ℕ) : euler s = ∑ t ∈ s.powerset, (num t:ℝ)⁻¹ := by
  rw [euler, prod_one_add]
  simp [prod_inv_distrib, num]

theorem powerset_sum (s : Finset ℕ) (k : ℕ) :
    ∑ t ∈ s.powerset, (k:ℝ) ^ #t * (num t:ℝ)⁻¹ ≤ euler s ^ k := by
  calc
    _ = ∏ p ∈ s, (1 + (k:ℝ) * (p:ℝ)⁻¹) := by
      simp [prod_one_add, prod_mul_distrib, prod_inv_distrib, num]
    _ ≤ _ := by
      rw [euler, ← prod_pow]
      exact prod_le_prod₀ (by intros; positivity) fun p _ =>
        one_add_mul_le_pow (le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)) k

theorem PrimeSet.sum_inv (hs : PrimeSet s) :
    ∑ p ∈ s, (p:ℝ)⁻¹ ≤ 2 * log (euler s) := by
  rw [euler, log_prod (by intros; positivity), mul_sum]
  apply sum_le_sum
  intro p hp
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (hs _ hp).one_lt
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (by positivity))
    (by norm_num : (0:ℝ) ≤ 2))
  field_simp
  linarith

theorem mertens_lower : ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → log x ≤ C * euler (primes x) := by
  obtain ⟨C,h⟩ := tau_moment 0
  simp only [pow_zero] at h
  refine ⟨C, fun x hx => le_trans (harmonic_lower hx) ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h x) (zero_le_one.trans (one_le_euler _)))
  rw [euler_eq, sum_mul_sum, ← sum_product']
  apply sum_cover (fun z => z.1 ^ 2 * num z.2) (by intros; positivity)
  intro n hn
  obtain ⟨s,hs,eq⟩ := exists_num (mem_upto.mp hn).1
  refine ⟨(squareRoot n,s), mem_product.mpr
    ⟨upto_dvd hn (squareRoot_dvd n),
      mem_powerset.mpr (hs.trans (factors_subset (mem_upto.mp hn).2))⟩,
    eq, ?_⟩
  exact le_of_eq ((congrArg (fun n : ℕ => (n:ℝ)⁻¹) eq.symm).trans (by simp [mul_comm]))

theorem PrimeSet.log_num (hs : PrimeSet s) :
    log (num s) = ∑ p ∈ s, log p := by
  rw [num, Nat.cast_prod]
  exact log_prod (fun _ hp => Nat.cast_ne_zero.mpr (hs _ hp).ne_zero)

/-- Each p occurs as a divisor of about x/p numbers, whose logs add to
at most x log x. -/
theorem sum_log_prime (hx : 1 ≤ x) :
    ∑ p ∈ primes x, log p * (p:ℝ)⁻¹ ≤ 2 * log x := by
  have hx' : 0 < x := by positivity
  apply (mul_le_mul_iff_right₀ (half_pos hx')).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ primes x, ∑ _n ∈ (upto x).filter (p ∣ ·), log p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp,hle⟩ := mem_primes.mp hp
      rw [sum_const, nsmul_eq_mul, card_upto_dvd x hp.ne_zero]
      have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
      have h : 1 ≤ x/p := (one_le_div (by positivity)).mpr hle
      have h' : 1 ≤ (⌊x/p⌋₊:ℝ) := Nat.one_le_cast.mpr (Nat.floor_pos.mpr h)
      have hh : (x/p)/2 ≤ (⌊x/p⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (x/p)]
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hh (log_nonneg hp'.le))
    _ = ∑ n ∈ upto x, ∑ p ∈ n.primeFactors, log p := by
      apply sum_comm'
      intro p n
      rw [mem_filter]
      constructor
      · rintro ⟨hp,hn,hd⟩
        exact ⟨Nat.mem_primeFactors.mpr ⟨(mem_primes.mp hp).1, hd, (mem_upto.mp hn).1⟩, hn⟩
      · rintro ⟨hp,hn⟩
        exact ⟨factors_subset (mem_upto.mp hn).2 hp, hn, (Nat.mem_primeFactors.mp hp).2.1⟩
    _ ≤ ∑ _n ∈ upto x, log x := by
      apply sum_le_sum
      intro n hn
      rw [← (factors n).log_num]
      obtain ⟨hm,hm'⟩ := mem_upto.mp (upto_dvd hn (Nat.prod_primeFactors_dvd n))
      exact log_le_log (by unfold num; positivity) hm'
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_upto, ← mul_assoc, div_mul_cancel₀ _ two_ne_zero]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le hx'.le) (log_nonneg hx)

/-- The mean log of a product under reciprocal weights. -/
theorem PrimeSet.weighted_log (hs : PrimeSet s) :
    ∑ t ∈ s.powerset, log (num t) * (num t:ℝ)⁻¹ ≤
      (∑ p ∈ s, log p * (p:ℝ)⁻¹) * euler s := by
  calc
    _ = ∑ t ∈ s.powerset, ∑ p ∈ t, log p * (num t:ℝ)⁻¹ := by
      exact sum_congr rfl fun t ht => by
        rw [(hs.sub (mem_powerset.mp ht)).log_num, sum_mul]
    _ = ∑ p ∈ s, ∑ t ∈ s.powerset with p ∈ t, log p * (num t:ℝ)⁻¹ := by
      apply sum_comm'
      intro t p
      rw [mem_filter, mem_powerset]
      exact (and_iff_left_of_imp (fun h => h.1 h.2)).symm
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro p hp
      rw [euler_eq, mul_sum]
      have hp' : 1 < (p:ℝ) := by exact_mod_cast (hs _ hp).one_lt
      apply sum_cover (insert p) (by intros; positivity)
      intro t ht
      obtain ⟨ht,hp⟩ := mem_filter.mp ht
      refine ⟨t.erase p, mem_powerset.mpr ((erase_subset ..).trans (mem_powerset.mp ht)),
        insert_erase hp, ?_⟩
      have he : num t = p * num (t.erase p) :=
        (congrArg num (insert_erase hp).symm).trans (num_insert (notMem_erase _ _))
      rw [he, Nat.cast_mul, mul_inv, mul_assoc]

theorem half_le_log_two : (1:ℝ)/2 ≤ log 2 := by
  exact le_trans (by norm_num) (one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2))

/-- Taking primes through x, the mean log (under reciprocal weights)
is at most 2 log x. Thus at least half the mass is already captured in
the harmonic sum up to the fourth power of x. -/
theorem mertens_upper (hx : 2 ≤ x) :
    euler (primes x) ≤ 12 * log x := by
  have hx' : 1 < x := by linarith
  let s := primes x
  have hs : PrimeSet s := primes_primeSet x
  let small (t : Finset ℕ) := num t ≤ x ^ 4
  have low : (∑ t ∈ s.powerset with small t, (num t:ℝ)⁻¹) ≤ 6*log x := by
    calc
      _ ≤ ∑ n ∈ upto (x^4), (n:ℝ)⁻¹ := by
        apply sum_cover Nat.primeFactors (by intros; positivity)
        intro t ht
        obtain ⟨ht,h⟩ := mem_filter.mp ht
        have ht' := hs.sub (mem_powerset.mp ht)
        exact ⟨num t, mem_upto.mpr ⟨ht'.num_ne, h⟩, ht'.factors_num, le_rfl⟩
      _ ≤ 1 + log (x^4) := harmonic_upper (one_le_pow₀ hx'.le)
      _ ≤ _ := by
        rw [log_pow, Nat.cast_ofNat]
        linarith [half_le_log_two.trans (log_le_log (by norm_num) hx)]
  have high : (∑ t ∈ s.powerset with ¬small t, (num t:ℝ)⁻¹) ≤ euler s / 2 := by
    have hxlog := log_pos hx'
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4*log x)).mp
    calc
      _ ≤ ∑ t ∈ s.powerset, log (num t) * (num t:ℝ)⁻¹ := by
        rw [mul_sum, sum_filter]
        apply sum_le_sum
        intro t ht
        split
        rename_i h
        · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          simpa [log_pow] using log_le_log (by positivity) (le_of_not_ge h)
        · have : 1 ≤ (num t:ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero
            (hs.sub (mem_powerset.mp ht)).num_ne)
          positivity
      _ ≤ 2*log x * euler s :=
        hs.weighted_log.trans (mul_le_mul_of_nonneg_right (sum_log_prime hx'.le)
          (zero_le_one.trans (one_le_euler _)))
      _ = _ := by ring
  have both := add_le_add low high
  rw [sum_filter_add_sum_filter_not, ← euler_eq] at both
  change euler s ≤ _
  linarith

/-- Short intervals: reciprocal sum over primes, in a logarithmic window of
length 2. -/
theorem PrimeSet.sum_inv_short (hs : PrimeSet s)
    (hx : ∀ p ∈ s, x ≤ log p) (z : ℝ) (hz : ∀ p ∈ s, |log p - z| ≤ 1) :
    ∑ p ∈ s, x * (p:ℝ)⁻¹ ≤ log 4 * exp 2 := by
  apply (mul_le_mul_iff_right₀ (exp_pos (z-1))).mp
  calc
    _ ≤ ∑ p ∈ s, log p := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      have hp' : 1 < (p:ℝ) := by exact_mod_cast (hs _ hp).one_lt
      rw [← mul_assoc, mul_inv_le_iff₀ (by positivity), mul_comm _ x]
      exact mul_le_mul (hx p hp) ((le_log_iff_exp_le (by positivity)).mp
        (by linarith [(abs_le.mp (hz p hp)).1])) (exp_pos _).le (log_nonneg hp'.le)
    _ ≤ Chebyshev.theta (exp (z+1)) := by
      rw [Chebyshev.theta_eq_sum_primesLE]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        apply mem_primes.mpr
        have hp' : 1 < (p:ℝ) := by exact_mod_cast (hs _ hp).one_lt
        exact ⟨hs _ hp, (log_le_iff_le_exp (by positivity)).mp
          (by linarith [(abs_le.mp (hz p hp)).2])⟩
      · intro p hp _
        exact log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
    _ ≤ log 4 * exp (z+1) := Chebyshev.theta_le_log4_mul_x (exp_pos _).le
    _ = _ := by rw [show z+1 = z-1+2 by ring, exp_add]; ring

/-- Basic upper bound on number of distinct prime factors. -/
theorem card_factors (hn : n ≠ 0) : #n.primeFactors ≤ 2 * log n := by
  have hle : log (num n.primeFactors) ≤ log n :=
    log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (factors n).num_ne))
      (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 2))
  rw [(factors n).log_num, mul_sum]
  refine le_trans (b := ∑ _p ∈ n.primeFactors, (1:ℝ)) (by simp) ?_
  apply sum_le_sum
  intro p hp
  have := half_le_log_two.trans (log_le_log (by norm_num)
    (show 2 ≤ (p:ℝ) by exact_mod_cast (factors n p hp).two_le))
  linarith

/-! ## A maximum-in-window divisor count -/

def window (n : ℕ) (x : ℝ) : Finset ℕ :=
  {d ∈ n.divisors | x ≤ log d ∧ log d ≤ x+1}

/-- A version of Hooley's Δ-function (closed log-windows of length 1). -/
def delta (n : ℕ) : ℝ := ↑(⨆ x, #(window n x))

theorem delta_nonneg (n : ℕ) : 0 ≤ delta n := Nat.cast_nonneg _

private theorem window_bdd (n : ℕ) : BddAbove (Set.range fun x => #(window n x)) := by
  refine ⟨#n.divisors, ?_⟩
  rintro _ ⟨x,rfl⟩
  exact card_filter_le ..

theorem exists_delta (n : ℕ) : ∃ x, (#(window n x):ℝ) = delta n := by
  obtain ⟨x,h⟩ := Nat.sSup_mem (Set.range_nonempty _) (window_bdd n)
  exact ⟨x, congrArg Nat.cast h⟩

theorem le_delta (n : ℕ) (x : ℝ) : #(window n x) ≤ delta n :=
  Nat.cast_le.mpr (le_ciSup (window_bdd n) x)

theorem delta_le_tau (n : ℕ) : delta n ≤ tau n := by
  obtain ⟨x,h⟩ := exists_delta n
  exact h ▸ Nat.cast_le.mpr (card_filter_le ..)

theorem delta_dvd (hn : n ≠ 0) (hm : m ∣ n) : delta m ≤ delta n := by
  obtain ⟨x,h⟩ := exists_delta m
  rw [← h]
  exact le_trans (Nat.cast_le.mpr (card_le_card
    (filter_subset_filter _ (Nat.divisors_subset_of_dvd hn hm)))) (le_delta n x)

theorem delta_mul (m n : ℕ) : delta (m*n) ≤ tau m * delta n := by
  obtain ⟨x,h⟩ := exists_delta (m*n)
  rw [← h]
  have hcov : #(window (m*n) x) ≤ #(m.divisors.sigma fun a => window n (x-log a)) := by
    apply card_le_card_of_surjOn (fun z => z.1*z.2)
    intro d hd
    obtain ⟨hd,hx⟩ := mem_filter.mp hd
    rw [Nat.divisors_mul] at hd
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hd
    refine ⟨⟨a,b⟩, mem_sigma.mpr ⟨ha, mem_filter.mpr ⟨hb,?_⟩⟩, rfl⟩
    dsimp
    rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors ha).ne')
      (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hb).ne')] at hx
    constructor <;> linarith
  refine (Nat.cast_le.mpr hcov).trans ?_
  rw [card_sigma, Nat.cast_sum, tau, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ _ => le_delta n _

/-- Bound the number of divisors in a general interval. -/
theorem delta_interval (hn : n ≠ 0) (hx : 0 < x) (hxy : x ≤ y)
    (h : ∀ d ∈ s, d ∣ n ∧ x ≤ d ∧ d ≤ y) :
    #s ≤ (1 + log (y/x)) * delta n := by
  let f (d : ℕ) := ⌊log d - log x⌋₊
  let ys := range (⌊log (y/x)⌋₊ + 1)
  have hy : 0 < y := hx.trans_le hxy
  have maps : Set.MapsTo f s ys := by
    intro d hd
    obtain ⟨_,hxd,hdy⟩ := h d hd
    apply mem_range.mpr
    apply Nat.lt_succ_iff.mpr
    apply Nat.floor_mono
    rw [log_div hy.ne' hx.ne']
    exact sub_le_sub (log_le_log (hx.trans_le hxd) hdy) le_rfl
  rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
  calc
    _ ≤ ∑ _i ∈ ys, delta n := by
      apply sum_le_sum
      intro i _
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (le_delta n (log x + i))
      intro d hdf
      obtain ⟨hd,rfl⟩ := mem_filter.mp hdf
      obtain ⟨hd,hxd,_⟩ := h d hd
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn⟩, ?_⟩
      have lo := Nat.floor_le (sub_nonneg.mpr (log_le_log hx hxd))
      have hi := Nat.lt_floor_add_one (log d - log x)
      unfold f
      constructor <;> linarith
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (delta_nonneg n)
      simpa [ys, add_comm] using Nat.floor_le (log_nonneg ((one_le_div hx).mpr hxy))

end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.KT
