module

public import OAI.NumberTheory.Langlands.MerBasic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Local L-factors (nonarchimedean)

`MerUnits.ofRoots q A` is the meromorphic function
`s ↦ ∏ a ∈ A, (1 - a q^(-s))⁻¹`, for `1 < q`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.MerUnits
open Complex

private lemma analytic_poly {q : ℕ} (hq : 1 < q) (a s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ 1 - a * (q : ℂ) ^ (-z)) s := by
  have h : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  simp only [cpow_def_of_ne_zero h]
  fun_prop

/-- Denominator factor `1 - a q^(-s)`. -/
@[no_expose] def eulerPoly (q : ℕ) (a : ℂ) : MerUnits :=
  if hq : 1 < q then
    ofEntire _ (analytic_poly hq a) <| by
      by_cases ha : a = 1
      · have : (1 : ℂ) ≠ q := by exact_mod_cast hq.ne
        exact ⟨-1, by simpa [ha] using sub_ne_zero.mpr this⟩
      · exact ⟨0, by simpa using sub_ne_zero.mpr (Ne.symm ha)⟩
  else 1

variable {q : ℕ}

lemma eulerPoly_apply (hq : 1 < q) (a s : ℂ) :
    eulerPoly q a s = 1 - a * (q : ℂ) ^ (-s) := by
  simp [eulerPoly, hq]

lemma ord_eulerPoly (hq : 1 < q) (a s : ℂ) :
    (eulerPoly q a).ord s = if a = (q : ℂ) ^ s then 1 else 0 := by
  have h : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have h' : (q : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (.inl h)
  split_ifs with hs
  · subst a
    rw [ord_eq_iff, show ⇑(eulerPoly q _) = _ from funext (eulerPoly_apply hq _)]
    have ha := analytic_poly hq ((q : ℂ) ^ s) s
    rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero]
    · simp
    · simp [cpow_neg, h']
    · have hd : HasDerivAt (fun x : ℂ ↦ -x) (-1) s := (hasDerivAt_id' s).neg
      rw [((hd.const_cpow (.inl h)).const_mul _).const_sub 1 |>.deriv]
      have hlog : log q ≠ 0 := fun hlog ↦ (show (q : ℂ) ≠ 1 by exact_mod_cast hq.ne') (by
        rw [← exp_log h, hlog, exp_zero])
      simp [h', hlog, cpow_neg]
  · rw [ord_eq_zero_iff, eulerPoly_apply hq, cpow_neg, ← div_eq_mul_inv]
    exact sub_ne_zero.mpr <| Ne.symm <| (div_eq_one_iff_eq h').not.mpr hs

/-- Local Euler factor with roots `A`, for `1 < q`. -/
def ofRoots (q : ℕ) (A : Multiset ℂ) : MerUnits :=
  (A.map (eulerPoly q)).prod⁻¹

@[simp] lemma ofRoots_zero (q : ℕ) : ofRoots q 0 = 1 := by simp [ofRoots]

@[simp] lemma ofRoots_cons (q : ℕ) (a : ℂ) (A : Multiset ℂ) :
    ofRoots q (a ::ₘ A) = (eulerPoly q a)⁻¹ * ofRoots q A := by
  simp [ofRoots, mul_comm]

@[simp] lemma ofRoots_singleton (q : ℕ) (a : ℂ) :
    ofRoots q {a} = (eulerPoly q a)⁻¹ := by simp [ofRoots]

@[simp] lemma ofRoots_add (q : ℕ) (A B : Multiset ℂ) :
    ofRoots q (A + B) = ofRoots q A * ofRoots q B := by
  simp [ofRoots, mul_comm]

lemma ord_ofRoots (hq : 1 < q) (A : Multiset ℂ) (s : ℂ) :
    (ofRoots q A).ord s = - (A.count ((q : ℂ) ^ s) : ℤ) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    rw [ofRoots_cons, ord_mul, ord_inv, ord_eulerPoly hq, ih, Multiset.count_cons]
    simp only [eq_comm (a := a)]
    split <;> omega

lemma ord_ofRoots_nonpos (hq : 1 < q) (A : Multiset ℂ) (s : ℂ) :
    (ofRoots q A).ord s ≤ 0 := by
  simp [ord_ofRoots hq]

lemma ofRoots_apply (hq : 1 < q) (A : Multiset ℂ) (s : ℂ) :
    ofRoots q A s = (A.map (fun a ↦ 1 - a * (q : ℂ) ^ (-s))).prod⁻¹ := by
  rw [← inv_inj, inv_inv, ← inv_apply]
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    have ha : 0 ≤ (eulerPoly q a).ord s := by rw [ord_eulerPoly hq]; split <;> simp
    have hA : 0 ≤ (ofRoots q A)⁻¹.ord s := by simp [ord_ofRoots_nonpos hq]
    rw [ofRoots_cons, mul_inv, inv_inv, mul_apply ha hA, eulerPoly_apply hq, ih,
      Multiset.map_cons, Multiset.prod_cons]

lemma ord_ofRoots_eq_zero (hq : 1 < q) {A : Multiset ℂ} {s : ℂ}
    (hs : ∀ a ∈ A, ‖a‖ < (q : ℝ) ^ s.re) :
    (ofRoots q A).ord s = 0 := by
  have : (q : ℂ) ^ s ∉ A := by
    intro h
    simpa [norm_natCast_cpow_of_pos (show 0 < q by omega)] using hs _ h
  simp [ord_ofRoots hq, this]

lemma translate_ofRoots (hq : 1 < q) (A : Multiset ℂ) (w : ℂ) :
    translate w (ofRoots q A) = ofRoots q (A.map ((q : ℂ) ^ (-w) * ·)) := by
  have h : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  ext s
  rw [translate_apply, ofRoots_apply hq, ofRoots_apply hq, Multiset.map_map,
    neg_add, cpow_add _ _ h]
  congr 3
  funext a
  simp only [Function.comp_apply]
  rw [mul_comm (_ ^ (-s)), ← mul_assoc, mul_comm a]

lemma ofRoots_sum (q : ℕ) {ι : Type*} (s : Finset ι) (A : ι → Multiset ℂ) :
    ofRoots q (∑ i ∈ s, A i) = ∏ i ∈ s, ofRoots q (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => simp [h, ih]

end OAI.NumberTheory.Langlands.MerUnits
