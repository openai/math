module

public import Mathlib.NumberTheory.ArithmeticFunction.LFunction
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Quadratic Euler factors

`eulerCoeff`: the local recursion, with arguments trace, determinant.
`euler`: Euler product, as an arithmetic function.
For modularity: use also for spherical Whittaker functions with unramified
parameters; if the Hecke scalar for the central double coset is `s`,
use determinant `q*s`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Filter
open scoped Classical

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Coefficients of a reciprocal quadratic. -/
def eulerCoeff (t d : R) : ℕ → R
  | 0 => 1
  | 1 => t
  | n+2 => t * eulerCoeff t d (n+1) - d * eulerCoeff t d n

@[simp]
lemma eulerCoeff_zero (t d : R) : eulerCoeff t d 0 = 1 :=
  eulerCoeff.eq_1 ..

@[simp]
lemma eulerCoeff_one (t d : R) : eulerCoeff t d 1 = t :=
  eulerCoeff.eq_2 ..

lemma eulerCoeff_add_two (t d : R) (n : ℕ) :
    eulerCoeff t d (n+2) = t * eulerCoeff t d (n+1) - d * eulerCoeff t d n :=
  eulerCoeff.eq_3 ..

lemma eulerCoeff_map {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (t d : R) (n : ℕ) :
    f (eulerCoeff t d n) = eulerCoeff (f t) (f d) n := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih₁ ih₂ => rw [eulerCoeff_add_two, map_sub, map_mul, map_mul, ih₁, ih₂,
      ← eulerCoeff_add_two]

lemma eulerCoeff_succ_split (a b : R) (n : ℕ) :
    eulerCoeff (a+b) (a*b) (n+1) = a * eulerCoeff (a+b) (a*b) n + b^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [eulerCoeff_add_two, ih]; ring

open PowerSeries

lemma mk_eulerCoeff (t d : R) :
    mk (eulerCoeff t d) = (1 - C t * X + C d * X^2).invOfUnit 1 := by
  apply left_inv_eq_right_inv _ (mul_invOfUnit _ _ (by simp))
  rw [mul_add, mul_sub, mul_one, sq]
  simp only [← mul_assoc]
  ext (_ | _ | n)
  all_goals simp only [map_add, map_sub, coeff_one, coeff_succ_mul_X, coeff_zero_mul_X,
    coeff_mul_C, coeff_mk]
  · simp
  · simp
  · rw [eulerCoeff_add_two, ite_eq_right (by omega)]
    ring

open ArithmeticFunction

/-- Euler product of reciprocal quadratics. -/
def euler (t d : Nat.Primes → R) : ArithmeticFunction R :=
  eulerProduct fun q : Nat.Primes => ofPowerSeries q (mk (eulerCoeff (t q) (d q)))

/-- For instance, one may apply this with the index equivalence induced by the norm on
the nonzero prime ideals of ℚ. -/
lemma euler_eq (t d : Nat.Primes → R) {ι : Type*} (e : ι ≃ Nat.Primes) :
    euler t d = eulerProduct fun i =>
      ofPowerSeries (e i)
        ((1 - C (t (e i)) * X + C (d (e i)) * X^2).invOfUnit 1) := by
  let : UniformSpace (ArithmeticFunction R) := ArithmeticFunction.uniformSpace
  simp_rw [← mk_eulerCoeff]
  exact (e.tprod_eq
    (fun q : Nat.Primes => ofPowerSeries q (mk (eulerCoeff (t q) (d q))))).symm

variable (t d : Nat.Primes → R)

lemma isMultiplicative_euler : (euler t d).IsMultiplicative :=
  isMultiplicative_eulerProduct _ fun q =>
    isMultiplicative_ofPowerSeries_of_isPrimePow _ q.prop.isPrimePow _ (by simp)

@[simp]
lemma euler_one : euler t d 1 = 1 := (isMultiplicative_euler ..).1

lemma euler_prime_pow (p : Nat.Primes) (k : ℕ) :
    euler t d (p.val ^ k) = eulerCoeff (t p) (d p) k := by
  let c := fun q => mk (eulerCoeff (t q) (d q))
  let f := fun q : Nat.Primes => ofPowerSeries q (c q)
  have cc (q) : (c q).constantCoeff = 1 := by simp [c]
  have peel {q : Nat.Primes} (hne : q ≠ p) (g : ArithmeticFunction R) :
      (f q * g) (p.val ^ k) = g (p.val ^ k) := by
    conv_rhs => rw [← one_mul g]
    rw [mul_apply, mul_apply]
    refine Finset.sum_congr rfl ?_
    rintro ⟨m, n⟩ h
    have dv : m ∣ p.val^k := ⟨n, (Nat.mem_divisorsAntidiagonal.mp h).1.symm⟩
    dsimp
    congr 1
    by_cases hm : m = 1
    · simp [f, hm, cc]
    unfold f
    rw [one_apply_ne hm, ofPowerSeries_apply q.prop.one_lt, Function.extend_apply']
    · rfl
    · rintro ⟨j, rfl⟩
      have dq := q.prop.dvd_of_dvd_pow
        ((dvd_pow_self q.val (show j ≠ 0 by rintro rfl; simp at hm)).trans dv)
      exact hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp dq))
  have : Northcott (fun q : Nat.Primes => q.val) :=
    ⟨fun b => (Set.finite_Iic b).preimage (Subtype.val_injective.injOn)⟩
  have H := tendsTo_eulerProduct_ofPowerSeries (fun q : Nat.Primes => q.val) c cc (p.val ^ k)
  obtain ⟨s, hs, hp⟩ := (H.and (eventually_finset_mem_atTop p)).exists
  refine hs.symm.trans ?_
  change (∏ q ∈ s, f q) _ = _
  clear hs H
  rw [← Finset.prod_erase_mul _ _ hp]
  suffices ∀ u : Finset Nat.Primes, p ∉ u →
      ((∏ q ∈ u, f q) * f p) (p.val ^ k) = eulerCoeff (t p) (d p) k from
    this _ (by simp)
  intro u
  induction u using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, one_mul]
    intro _
    exact (ofPowerSeries_apply_pow p.prop.one_lt ..).trans (coeff_mk ..)
  | @insert q u h ih =>
    intro hp
    rw [Finset.mem_insert, not_or] at hp
    obtain ⟨hne, hpu⟩ := hp
    rw [Finset.prod_insert h, mul_assoc, peel (Ne.symm hne)]
    exact ih hpu

lemma euler_prime (p : Nat.Primes) : euler t d p.val = t p := by
  simpa using euler_prime_pow t d p 1

lemma euler_hecke (p : Nat.Primes) (n : ℕ) :
    t p * euler t d n = euler t d (p.val * n) +
      d p * (if p.val ∣ n then euler t d (n/p.val) else 0) := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  by_cases h : p.val ∣ n
  · obtain ⟨n, rfl⟩ := h
    rw [ite_eq_left (dvd_mul_right ..), Nat.mul_div_cancel_left _ p.prop.pos]
    obtain ⟨k, n, hp, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (right_ne_zero_of_mul hn)
      p.val p.prop.ne_one
    have aux (l : ℕ) : euler t d (p.val^l * n) =
        eulerCoeff (t p) (d p) l * euler t d n := by
      rw [(isMultiplicative_euler ..).map_mul_of_coprime ((p.prop.coprime_iff_not_dvd.mpr hp).pow_left _),
        euler_prime_pow]
    rw [← mul_assoc p.val (p.val^k), ← pow_succ', ← mul_assoc p.val (p.val^_),
      ← pow_succ', aux, aux, aux, eulerCoeff_add_two]
    ring
  · rw [ite_eq_right h, mul_zero, add_zero,
      (isMultiplicative_euler ..).map_mul_of_coprime (p.prop.coprime_iff_not_dvd.mpr h), euler_prime]

lemma eq_euler_iff (a : ArithmeticFunction R) :
    a = euler t d ↔ a 1 = 1 ∧ ∀ (p : Nat.Primes) (n : ℕ),
      t p * a n = a (p.val * n) + d p * (if p.val ∣ n then a (n/p.val) else 0) := by
  refine ⟨by rintro rfl; exact ⟨euler_one .., euler_hecke t d⟩, ?_⟩
  rintro ⟨ho, h⟩
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl|hn
    · simp
    rcases eq_or_ne n 1 with rfl|hn1
    · rw [ho, euler_one]
    obtain ⟨q, hq, dv⟩ := Nat.exists_prime_and_dvd hn1
    let p : Nat.Primes := ⟨q, hq⟩
    change p.val ∣ n at dv
    obtain ⟨k, rfl⟩ := dv
    have hk : k < p.val * k :=
      lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)) hq.one_lt
    specialize h p k
    rw [ih k hk, ih _ ((Nat.div_le_self ..).trans_lt hk), euler_hecke] at h
    exact (add_right_cancel h).symm

lemma map_euler {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) :
    f (euler t d n) = euler (f ∘ t) (f ∘ d) n := by
  let a : ArithmeticFunction S := ⟨f ∘ euler t d, by simp⟩
  suffices a = euler (f ∘ t) (f ∘ d) from congrArg (fun g : ArithmeticFunction S => g n) this
  rw [eq_euler_iff]
  simp only [a, ArithmeticFunction.coe_mk, Function.comp_apply]
  refine ⟨by simp, fun p k => ?_⟩
  rw [← map_mul, euler_hecke, map_add, map_mul f, apply_ite f, _root_.map_zero]

/-- The prime support packaged exactly as a finset of `Nat.Primes`. -/
def eulerSupport (n : ℕ) : Finset Nat.Primes := n.primeFactors.subtype Nat.Prime

lemma mem_eulerSupport {p : Nat.Primes} {n : ℕ} :
    p ∈ eulerSupport n ↔ n.factorization p.val ≠ 0 := by
  exact (Finset.mem_subtype).trans
    ((Nat.support_factorization n) ▸ Finsupp.mem_support_iff)

lemma prod_eulerSupport {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∏ p ∈ eulerSupport n, f p.val = ∏ p ∈ n.primeFactors, f p :=
  Finset.prod_subtype_of_mem f (fun _ => Nat.prime_of_mem_primeFactors)

lemma prod_pow_eulerSupport {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ eulerSupport n, p.val ^ n.factorization p.val = n := by
  rw [prod_eulerSupport n (fun p => p ^ n.factorization p), ← Nat.support_factorization]
  exact Nat.prod_factorization_pow_eq_self hn

lemma euler_prod {n : ℕ} (hn : n ≠ 0) :
    euler t d n = ∏ p ∈ eulerSupport n, eulerCoeff (t p) (d p) (n.factorization p.val) := by
  rw [(isMultiplicative_euler t d).multiplicative_factorization _ hn,
    Finsupp.prod, Nat.support_factorization, ← prod_eulerSupport]
  exact Finset.prod_congr rfl fun p _ => euler_prime_pow t d p _

end OAI.NumberTheory.Transcendence.Modularity
