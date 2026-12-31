module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import Mathlib.Data.Multiset.Fintype
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Elementary symmetric functions and power sums

Newton identities and recovery from elementary symmetric functions / power sums
for multisets. We need the commutative-ring generality for simultaneous Satake equations.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Extensions.Multiset
open _root_.Multiset
open Extensions

section CommSemiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (s : Multiset R) (x : R) (k : ℕ)

-- Mathlib now registers `Multiset.esymm_zero` for simplification.
theorem _root_.OAI.NumberTheory.Langlands.Multiset.esymm_zero : s.esymm 0 = 1 := by
  simp [esymm]

theorem esymm_one : s.esymm 1 = s.sum := by
  simp [esymm, powersetCard_one]

theorem _root_.OAI.NumberTheory.Langlands.Multiset.esymm_of_card_lt {k : ℕ} (h : s.card < k) : s.esymm k = 0 := by
  simp [esymm, powersetCard_eq_empty _ h]

theorem esymm_card : s.esymm s.card = s.prod := by
  simp [esymm, powersetCard_self]

theorem esymm_cons_succ : (x ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + x * s.esymm k := by
  simp [esymm, powersetCard_cons, sum_map_mul_left]

theorem esymm_map_mul : (s.map (x * ·)).esymm k = x ^ k * s.esymm k :=
  (pow_smul_esymm x k s).symm

theorem esymm_map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) :
    (s.map f).esymm k = f (s.esymm k) := by
  simp [esymm, powersetCard_map, map_multiset_sum, map_multiset_prod]

theorem prod_mul_esymm_reciprocal {α : Type*} (t : Multiset α)
    (f g : α → R) (h : ∀ a ∈ t, f a * g a = 1)
    {k l : ℕ} (hcard : k + l = t.card) :
    (t.map f).prod * (t.map g).esymm k = (t.map f).esymm l := by
  induction t using Multiset.induction_on generalizing k l with
  | empty =>
    rw [card_zero] at hcard
    have : k = 0 := by omega
    have : l = 0 := by omega
    subst k l
    simp
  | @cons a t ih =>
    rw [card_cons] at hcard
    cases k with
    | zero =>
      rw [esymm_zero, mul_one]
      symm
      convert esymm_card _
      simp only [card_map, card_cons]
      omega
    | succ k =>
      have ih' := @ih (fun x hx ↦ h x (mem_cons_of_mem hx))
      rw [map_cons, prod_cons, map_cons, esymm_cons_succ, mul_add, mul_assoc,
        mul_mul_mul_comm (f a) _ (g a), h a (mem_cons_self _ _), one_mul,
        ih' (show k + l = t.card by omega)]
      cases l with
      | zero =>
        rw [esymm_of_card_lt, mul_zero, mul_zero, zero_add, esymm_zero, esymm_zero]
        rw [card_map]
        omega
      | succ l =>
        rw [ih' (show k + 1 + l = t.card by omega), esymm_cons_succ, add_comm]

end CommSemiring

theorem prod_mul_esymm_inv {R : Type*} [Semifield R]
    (s : Multiset R) (h : 0 ∉ s) {k : ℕ} (hk : k ≤ s.card) :
    s.prod * (s.map (·⁻¹)).esymm k = s.esymm (s.card - k) := by
  simpa only [map_id'] using prod_mul_esymm_reciprocal s (fun x ↦ x) (·⁻¹)
    (fun x hx ↦ mul_inv_cancel₀ fun he ↦ h (he ▸ hx))
    (Nat.add_sub_of_le hk)

section CommRing

variable {R : Type*} [CommRing R] (s : Multiset R)

private theorem eval_esymm [DecidableEq R] (k : ℕ) :
    (MvPolynomial.eval (fun x : s ↦ (x : R))) (MvPolynomial.esymm s R k) =
      s.esymm k := by
  rw [MvPolynomial.esymm_eq_multiset_esymm, ← esymm_map, map_map]
  simp [map_univ_coe]

private theorem eval_psum [DecidableEq R] (k : ℕ) :
    (MvPolynomial.eval (fun x : s ↦ (x : R))) (MvPolynomial.psum s R k) =
      s.powerSum k := by
  simp [MvPolynomial.psum]
  rw [powerSum, ← map_univ]
  rfl

theorem mul_esymm_eq_sum (k : ℕ) :
    k * s.esymm k = (-1) ^ (k + 1) *
      ∑ a ∈ Finset.antidiagonal k with a.1 < k,
        (-1) ^ a.1 * s.esymm a.1 * s.powerSum a.2 := by
  classical
  simpa [eval_esymm, eval_psum] using congrArg (MvPolynomial.eval (fun x : s ↦ (x : R)))
    (MvPolynomial.mul_esymm_eq_sum s R k)

theorem powerSum_eq_mul_esymm_sub_sum (k : ℕ) (h : 0 < k) :
    s.powerSum k = (-1) ^ (k + 1) * k * s.esymm k -
      ∑ a ∈ Finset.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
        (-1) ^ a.1 * s.esymm a.1 * s.powerSum a.2 := by
  classical
  simpa [eval_esymm, eval_psum] using congrArg (MvPolynomial.eval (fun x : s ↦ (x : R)))
    (MvPolynomial.psum_eq_mul_esymm_sub_sum s R k h)

theorem esymm_eq_of_powerSum_eq_of_regular (t : Multiset R) (k : ℕ)
    (hreg : ∀ i : ℕ, 0 < i → i ≤ k → IsLeftRegular (i : R))
    (h : ∀ i, 0 < i → i ≤ k → s.powerSum i = t.powerSum i) :
    s.esymm k = t.esymm k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain rfl | hk := k.eq_zero_or_pos
    · simp
    apply hreg k hk le_rfl
    dsimp only
    rw [mul_esymm_eq_sum, mul_esymm_eq_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun a ha ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha
    rw [ih a.1 ha.2 (fun i hi h' ↦ hreg i hi (le_trans h' ha.2.le))
      (fun i hi h' ↦ h i hi (le_trans h' ha.2.le)), h a.2 (by omega) (by omega)]

theorem powerSum_eq_of_esymm_eq (t : Multiset R)
    (hcard : s.card = t.card) (h : ∀ i, s.esymm i = t.esymm i)
    (k : ℕ) : s.powerSum k = t.powerSum k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain rfl | hk := k.eq_zero_or_pos
    · simp [hcard]
    rw [powerSum_eq_mul_esymm_sub_sum s k hk, powerSum_eq_mul_esymm_sub_sum t k hk, h]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun a ha ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo] at ha
    rw [ih a.2 (by omega), h]

theorem eq_of_esymm_eq [IsDomain R] (t : Multiset R)
    (hcard : s.card = t.card) (h : ∀ i, 0 < i → i ≤ s.card → s.esymm i = t.esymm i) :
    s = t := by
  rw [← Polynomial.roots_multiset_prod_X_sub_C s, ← Polynomial.roots_multiset_prod_X_sub_C t]
  congr 1
  rw [prod_X_sub_X_eq_sum_esymm, prod_X_sub_X_eq_sum_esymm, ← hcard]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain rfl | hi' := i.eq_zero_or_pos
  · simp
  rw [h i hi' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

theorem eq_of_powerSum_eq [IsDomain R] [CharZero R] (t : Multiset R)
    (hcard : s.card = t.card) (h : ∀ i, 0 < i → i ≤ s.card → s.powerSum i = t.powerSum i) :
    s = t :=
  eq_of_esymm_eq s t hcard fun k _ hk ↦
    esymm_eq_of_powerSum_eq_of_regular s t k
      (fun _ hi _ _ _ ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr hi.ne'))
      (fun i hi h' ↦ h i hi (le_trans h' hk))

theorem eq_of_all_powerSum_eq [IsDomain R] [CharZero R] (t : Multiset R)
    (h : ∀ i, s.powerSum i = t.powerSum i) : s = t :=
  eq_of_powerSum_eq s t (by simpa using h 0) (fun i _ _ ↦ h i)

end CommRing

end OAI.NumberTheory.Langlands.Extensions.Multiset
