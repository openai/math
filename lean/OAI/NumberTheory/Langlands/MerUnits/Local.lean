module

public import OAI.NumberTheory.Langlands.MerUnits.LocalFinite
public import OAI.NumberTheory.Langlands.MerUnits.Gamma

/-!
# Local L-factors

The multiset `A` of shifts is understood after converting `Γℂ` to two copies of `Γℝ`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.MerUnits
open Classical

/-- Product of `Γℝ(s+μ)`. -/
def ofShifts (A : Multiset ℂ) : MerUnits :=
  (A.map fun μ ↦ Gammaℝ.translate μ).prod

@[simp] lemma ofShifts_zero : ofShifts 0 = 1 := by simp [ofShifts]

@[simp] lemma ofShifts_cons (μ : ℂ) (A : Multiset ℂ) :
    ofShifts (μ ::ₘ A) = Gammaℝ.translate μ * ofShifts A := by simp [ofShifts]

@[simp] lemma ofShifts_singleton (μ : ℂ) :
    ofShifts {μ} = Gammaℝ.translate μ := by simp [ofShifts]

@[simp] lemma ofShifts_add (A B : Multiset ℂ) :
    ofShifts (A + B) = ofShifts A * ofShifts B := by simp [ofShifts]

lemma ofShifts_sum {ι : Type*} (s : Finset ι) (A : ι → Multiset ℂ) :
    ofShifts (∑ i ∈ s, A i) = ∏ i ∈ s, ofShifts (A i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => simp [h, ih]

lemma ofShifts_Gammaℂ (μ : ℂ) : ofShifts {μ, μ+1} = Gammaℂ.translate μ := by
  change ofShifts (μ ::ₘ (μ + 1) ::ₘ 0) = _
  simp [Gammaℂ_eq]

lemma translate_ofShifts (A : Multiset ℂ) (w : ℂ) :
    translate w (ofShifts A) = ofShifts (A.map (w + ·)) := by
  simp [ofShifts, map_multiset_prod]

lemma ord_ofShifts (A : Multiset ℂ) (s : ℂ) :
    (ofShifts A).ord s = - (A.countP (fun μ ↦ ∃ n : ℕ, s + μ = -(2 * n)) : ℤ) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    rw [ofShifts_cons, ord_mul, ih, ord_translate, ord_Gammaℝ, Multiset.countP_cons]
    split <;> omega

lemma ord_ofShifts_nonpos (A : Multiset ℂ) (s : ℂ) :
    (ofShifts A).ord s ≤ 0 := by simp [ord_ofShifts]

lemma ord_ofShifts_eq_zero {A : Multiset ℂ} {s : ℂ}
    (h : ∀ μ ∈ A, 0 < s.re + μ.re) : (ofShifts A).ord s = 0 := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons μ A ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at h
    rw [ofShifts_cons, ord_mul, ih h.2, ord_translate, ord_Gammaℝ_of_re_pos h.1, add_zero]

private lemma mul_apply_nonpos' {f g : MerUnits} {s : ℂ}
    (hf : f.ord s ≤ 0) (hg : g.ord s ≤ 0) : (f * g) s = f s * g s := by
  rw [← inv_inj, ← inv_apply, mul_inv, mul_apply (by simp [hf]) (by simp [hg])]
  simp [mul_comm]

lemma ofShifts_apply (A : Multiset ℂ) (s : ℂ) :
    ofShifts A s = (A.map fun μ ↦ Complex.Gammaℝ (s + μ)).prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons μ A ih =>
    have h : (Gammaℝ.translate μ).ord s ≤ 0 := by
      rw [ord_translate, ord_Gammaℝ]
      split <;> simp
    rw [ofShifts_cons, mul_apply_nonpos' h (ord_ofShifts_nonpos _ _), ih,
      translate_apply, Gammaℝ_apply, Multiset.map_cons, Multiset.prod_cons]

end OAI.NumberTheory.Langlands.MerUnits
