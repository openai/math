module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Degree
import Mathlib.RingTheory.Valuation.IsTrivialOn

/-!
# Fibers of a map to the line
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open Polynomial

variable {F : Type} [Field F] [Algebra K F]
variable {x : F} {P : Place F}

namespace Place

variable (P)

private theorem val_le_iff {y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.valSub.valuation x ≤ P.valSub.valuation y ↔ P.ord y ≤ P.ord x := by
  rw [← P.reg_div_iff hx hy, ← P.mem_valSub, ← P.valSub.valuation_le_one_iff, map_div₀,
    div_le_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero _).mpr hy))]

private theorem val_eq_iff {y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.valSub.valuation x = P.valSub.valuation y ↔ P.ord x = P.ord y := by
  rw [le_antisymm_iff, val_le_iff P hx hy, val_le_iff P hy hx, and_comm, ← le_antisymm_iff]

private theorem ord_eq_of_val_eq {y : F}
    (h : P.valSub.valuation x = P.valSub.valuation y) :
    P.ord x = P.ord y := by
  have hz : x = 0 ↔ y = 0 := by
    rw [← map_eq_zero P.valSub.valuation, h, map_eq_zero]
  by_cases hx : x = 0
  · rw [hx, hz.mp hx]
  exact (val_eq_iff P hx (mt hz.mpr hx)).mp h


theorem ord_aeval_of_neg (h : P.ord x < 0) (p : K[X]) :
    P.ord (aeval x p) = p.natDegree * P.ord x := by
  by_cases hp : p = 0
  · simp [hp]
  have : P.valSub.valuation.IsTrivialOn K := by
    refine ⟨fun a ha => ?_⟩
    rw [← P.valSub.valuation.map_one,
      val_eq_iff P ((_root_.map_ne_zero _).mpr ha) one_ne_zero]
    simp
  have hv : 1 < P.valSub.valuation x := by
    rwa [← not_le, P.valSub.valuation_le_one_iff, P.mem_valSub, Reg, not_le]
  rw [← P.ord_pow]
  exact ord_eq_of_val_eq P (by
    rw [map_pow]
    exact valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x hv hp)

theorem value_aeval [PlaceTheory] [IsCurve F] (x : F) {p : K[X]} (hp : 0 < p.natDegree) :
    P.value (aeval x p) = (P.value x).map (fun a => p.eval a) := by
  rcases lt_or_ge (P.ord x) 0 with h | h
  · have hn : P.ord (aeval x p) < 0 := by
      rw [P.ord_aeval_of_neg h]
      exact mul_neg_of_pos_of_neg (by exact_mod_cast hp) h
    rw [P.value_eq_none_iff.mpr hn, P.value_eq_none_iff.mpr h]
    rfl
  rw [P.value_eq_some h, P.value_eq_some (P.reg_aeval h p), P.res_aeval h]
  rfl

end Place


section

variable [FinitenessOfSupport] [IsCurve F]

theorem poles_aeval (x : F) (p : K[X]) :
    poles (aeval x p) = p.natDegree • poles x := by
  ext P
  rw [Finsupp.smul_apply]
  rcases lt_or_ge (P.ord x) 0 with h | h
  · rw [poles_apply, P.ord_aeval_of_neg h, poles_apply_of_neg h, nsmul_eq_mul, ← mul_neg]
    exact max_eq_left (mul_nonneg (Int.natCast_nonneg _) (neg_nonneg.mpr h.le))
  rw [poles_apply_eq_zero.mpr h, smul_zero, poles_apply_eq_zero]
  exact P.reg_aeval h p

theorem fdeg_aeval (x : F) (p : K[X]) :
    fdeg (aeval x p) = p.natDegree * fdeg x := by
  refine Int.ofNat_inj.mp ?_
  rw [← deg_poles, poles_aeval, map_nsmul, deg_poles, nsmul_eq_mul, Nat.cast_mul]

end

/-- Fiber divisor, with multiplicity. -/
def fiberDiv (x : F) : Option K → Divisor F
  | none => poles x
  | some a => poles (x - algebraMap K F a)⁻¹

variable [DivisorTheory] [IsCurve F]

theorem Nonconstant.aeval (hx : Nonconstant x) {p : K[X]} (hp : 0 < p.natDegree) :
    Nonconstant (Polynomial.aeval x p) := by
  rw [← fdeg_pos_iff, fdeg_aeval]
  exact mul_pos hp hx.fdeg_pos

omit [DivisorTheory] [IsCurve F] in
theorem fiberDiv_nonneg (x : F) (a) : 0 ≤ fiberDiv x a := by
  cases a <;> exact poles_nonneg _


theorem fiberDiv_some (x : F) (a : K) :
    fiberDiv x (some a) = poles x + divs (x - algebraMap K F a) := by
  rw [fiberDiv, poles_inv, poles_sub_C]

theorem deg_fiberDiv (x : F) (a) : deg (fiberDiv x a) = fdeg x := by
  cases a with
  | none => exact deg_poles _
  | some => rw [fiberDiv_some, map_add, deg_divs, add_zero, deg_poles]

namespace Nonconstant

theorem fiberDiv_pos (hx : Nonconstant x) {a} :
    0 < fiberDiv x a P ↔ P.value x = a := by
  cases a with
  | none => rw [fiberDiv, poles_apply_pos, P.value_eq_none_iff]
  | some a =>
      rw [fiberDiv, poles_apply_pos, P.ord_inv, neg_neg_iff_pos,
        P.value_eq_iff_van, P.van_iff ((hx.sub_algebraMap a).ne_zero)]

theorem fiberDiv_support (hx : Nonconstant x) (a) :
    ((fiberDiv x a).support : Set (Place F)) = fiber x a := by
  ext P
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  exact (fiberDiv_nonneg x a P).lt_iff_ne'.symm.trans hx.fiberDiv_pos

theorem finite_fiber (hx : Nonconstant x) (a) : (fiber x a).Finite := by
  rw [← hx.fiberDiv_support]
  exact Finset.finite_toSet _

theorem ncard_fiber_le (hx : Nonconstant x) (a) : (fiber x a).ncard ≤ fdeg x := by
  rw [← hx.fiberDiv_support, Set.ncard_coe_finset]
  have := support_card_le_deg (fiberDiv_nonneg x a)
  rw [deg_fiberDiv] at this
  exact_mod_cast this


theorem ncard_fiber_eq_iff (hx : Nonconstant x) (a) :
    (fiber x a).ncard = fdeg x ↔ ∀ P, fiberDiv x a P ≤ 1 := by
  let D := fiberDiv x a
  have h (P) (hp : P ∈ D.support) : 1 ≤ D P :=
    Int.add_one_le_iff.mpr ((fiberDiv_nonneg x a P).lt_of_ne' (Finsupp.mem_support_iff.mp hp))
  have hone : (D.support.card : ℤ) = ∑ _P ∈ D.support, (1 : ℤ) := by simp
  rw [← hx.fiberDiv_support, Set.ncard_coe_finset, ← Int.ofNat_inj, hone,
    ← deg_fiberDiv x a, deg_apply, Finset.sum_eq_sum_iff_of_le h]
  refine ⟨fun eq P => ?_, fun le P hp => (h P hp).antisymm (le P)⟩
  by_cases hp : P ∈ D.support
  · exact (eq P hp).ge
  exact le_trans (Finsupp.notMem_support_iff.mp hp).le zero_le_one

theorem value_surjective (hx : Nonconstant x) :
    Function.Surjective (fun P : Place F => P.value x) := by
  intro a
  obtain ⟨P, h⟩ := exists_coeff_pos (D := fiberDiv x a)
    (by rw [deg_fiberDiv]; exact_mod_cast hx.fdeg_pos)
  exact ⟨P, hx.fiberDiv_pos.mp h⟩

theorem exists_value (hx : Nonconstant x) (a) : ∃ P : Place F, P.value x = a :=
  hx.value_surjective a

end Nonconstant

instance : Infinite (Place F) := by
  obtain ⟨x, hx⟩ := exists_nonconstant F
  exact Infinite.of_surjective _ hx.value_surjective

end OAI.NumberTheory.Vojta.Unbounded.Four
