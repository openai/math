module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.NNReal.Defs

/-!
# Avoidance over a residue grid
-/

namespace SAV.Polar

open MvPolynomial IsLocalRing

variable {K ι : Type*} [Field K]

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

private lemma integral_reduction (v : Valuation K Γ)
    (P : MvPolynomial ι K) (hP : P ≠ 0) :
    ∃ Q : MvPolynomial ι v.valuationSubring,
      map (residue v.valuationSubring) Q ≠ 0 ∧ Q.support ⊆ P.support ∧
      ∃ c, map v.valuationSubring.subtype Q = C c * P := by
  let A := v.valuationSubring
  obtain ⟨m, hm, h⟩ := P.support.exists_max_image (fun k => v (P.coeff k))
      (support_nonempty.mpr hP)
  have hm' : P.coeff m ≠ 0 := mem_support_iff.mp hm
  let c := (P.coeff m)⁻¹
  have hc (i) : v (c * P.coeff i) ≤ 1 := by
    by_cases hi : P.coeff i = 0
    · simp [hi]
    rw [map_mul, show v c = (v (P.coeff m))⁻¹ from map_inv₀ ..]
    exact (inv_mul_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hm'))).mpr
      (h i (mem_support_iff.mpr hi))
  have hP' : C c * P ∈ Set.range ⇑(map A.subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    rintro z hz
    obtain ⟨i, _, rfl⟩ := mem_coeffs_iff.mp hz
    rw [coeff_C_mul]
    exact ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := hP'
  have he (i) : (Q.coeff i).val = c * P.coeff i := by
    simpa [coeff_map, coeff_C_mul] using congrArg (fun p => AddMonoidAlgebra.coeff p i) hQ
  refine ⟨Q, fun hz => ?_, fun i hi => ?_, c, hQ⟩
  · have hmQ : Q.coeff m = 1 := Subtype.ext ((he m).trans (inv_mul_cancel₀ hm'))
    have := congrArg (fun p => AddMonoidAlgebra.coeff p m) hz
    simp [coeff_map, hmQ] at this
  · refine mem_support_iff.mpr fun hn => mem_support_iff.mp hi (Subtype.ext ?_)
    simp [he, hn]

private lemma avoid_valuation [Finite ι] (v : Valuation K Γ) (s : Finset K)
    (hint : ∀ a ∈ s, v a ≤ 1)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 1 ≤ v (a - b))
    (P : MvPolynomial ι K) (hP : P ≠ 0) (hd : P.totalDegree < s.card) :
    ∃ x : ι → K, (∀ i, x i ∈ s) ∧
      ∀ y, (∀ i, v (y i - x i) < 1) → eval y P ≠ 0 := by
  let A := v.valuationSubring
  have hclose (a b : A) :
      residue A a = residue A b ↔ v (a.val - b.val) < 1 := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    rfl
  let g (a : s) : A := ⟨a, hint _ a.2⟩
  let f : s ↪ ResidueField A :=
    ⟨fun a => residue A (g a), fun a b h => by
      apply Subtype.ext
      by_contra e
      exact (hsep _ a.2 _ b.2 e).not_gt ((hclose _ _).mp h)⟩
  let t := s.attach.map f
  obtain ⟨Q, hQ0, hQd, c, hQ⟩ := integral_reduction v P hP
  let R := map (residue A) Q
  have hd' (i) : degreeOf i R < t.card := by
    have hdeg : R.totalDegree ≤ P.totalDegree :=
      Finset.sup_mono ((support_map_subset _ _).trans hQd)
    exact (degreeOf_le_totalDegree R i).trans_lt (hdeg.trans_lt (by simpa [t] using hd))
  have hgood := mt (eq_zero_of_eval_zero_at_prod_finset R (fun _ => t) hd') hQ0
  push Not at hgood
  obtain ⟨x, hx, hx'⟩ := hgood
  choose a _ ha using fun i => Finset.mem_map.mp (hx i)
  refine ⟨fun i => a i, fun i => (a i).2, fun y hy hz => hx' ?_⟩
  have hy' (i) : v (y i) ≤ 1 := by
    rw [← sub_add_cancel (y i) (a i)]
    exact (v.map_add _ _).trans (max_le (hy i).le (hint _ (a i).2))
  let b (i) : A := ⟨y i, hy' i⟩
  have hb : eval b Q = 0 := by
    apply_fun A.subtype
    · rw [map_eval, hQ, show ⇑A.subtype ∘ b = y from rfl, map_mul, hz, mul_zero, map_zero]
    · exact Subtype.val_injective
  have hx : residue A ∘ b = x :=
    funext fun i => ((hclose (b i) (g (a i))).mpr (hy i)).trans (ha i)
  simpa only [map_eval, hx, map_zero] using congrArg (residue A) hb

/-- A nonzero polynomial of degree less than the size of a residue
grid is nonvanishing on a whole residue class. -/
public theorem avoid [Finite ι] (v : AbsoluteValue K ℝ)
    (hv : ∀ a b, v (a + b) ≤ max (v a) (v b)) (s : Finset K)
    (hint : ∀ a ∈ s, v a ≤ 1)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 1 ≤ v (a - b))
    (P : MvPolynomial ι K) (hP : P ≠ 0) (hd : P.totalDegree < s.card) :
    ∃ x : ι → K, (∀ i, x i ∈ s) ∧
      ∀ y, (∀ i, v (y i - x i) < 1) → eval y P ≠ 0 := by
  let w : Valuation K NNReal := {
    toFun := fun x => ⟨v x, v.nonneg x⟩
    map_zero' := Subtype.ext (map_zero v)
    map_one' := Subtype.ext (map_one v)
    map_mul' := fun x y => Subtype.ext (map_mul v x y)
    map_add_le_max' := fun x y => hv x y
  }
  exact avoid_valuation w s hint hsep P hP hd

end SAV.Polar
