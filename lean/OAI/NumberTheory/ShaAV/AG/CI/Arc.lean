module

public import OAI.NumberTheory.ShaAV.AG.CI.Transverse
public import OAI.NumberTheory.ShaAV.Smooth.Arc
public import OAI.NumberTheory.ShaAV.Smooth.Velocity
import OAI.NumberTheory.ShaAV.Inf.Eval

/-!
# Test transversality on a regular arc
-/

public section

namespace SAV.AV

open MvPowerSeries

variable [SmoothKit] (X : AV) {ι : Type*} {d : ℕ} {f : ι → X → ℂ}

/-- Linear coefficients test with formal form evaluation. -/
lemma transverseAt_iff_form
    (hf : ∀ i, f i ∈ X.forms d) {x : X}
    (ξ : X.Arc (Fin X.g)) (hb : ξ.base = x) (hv : LinearIndependent ℂ ξ.velocity) :
    X.TransverseAt x d f ↔
      ∀ h : Fin X.g → ℂ,
        (∀ i, ∑ j, h j * coeff (Finsupp.single j 1) (ξ.form d (f i)) = 0) → h = 0 := by
  subst x
  choose P hP he using fun i => X.mem_forms.mp (hf i)
  have hspan : Submodule.span ℂ (Set.range ξ.velocity) =
      X.tangent ξ.base (X.lead ξ.base) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr ξ.velocity_mem_tangent)
    · rw [finrank_span_eq_card hv, Fintype.card_fin, X.finrank_tangent (by simp)]
  have ht (h : Fin X.g → ℂ) (i : ι) :
      ∑ j, h j * coeff (Finsupp.single j 1) (ξ.form d (f i)) =
        dPol (P i) (X.coord ξ.base) (∑ j, h j • ξ.velocity j) := by
    simp only [← he i, ξ.form_ev (hP i), map_sum, map_smul, ξ.dPol_velocity, smul_eq_mul]
  rw [X.transverseAt_iff hP he, ← hspan]
  simp_rw [ht]
  simp_rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · intro H h hh
    exact funext (Fintype.linearIndependent_iff.mp hv h (H _ ⟨h,rfl⟩ hh))
  · rintro H _ ⟨h,rfl⟩ hh
    simp [H h hh]

/-- Linear coefficients test with evaluation in a coordinate chart. -/
lemma transverseAt_iff_velocity
    (hf : ∀ i, f i ∈ X.forms d) {x : X} (hx : x ∈ zeros f)
    (ξ : X.Arc (Fin X.g)) (hb : ξ.base = x) (hv : LinearIndependent ℂ ξ.velocity)
    {k : X.ι} (hk : X.coord x k ≠ 0) :
    X.TransverseAt x d f ↔
      ∀ h : Fin X.g → ℂ,
        (∀ i, ∑ j, h j * coeff (Finsupp.single j 1)
          (ξ.eval fun y => f i y / X.coord y k ^ d) = 0) → h = 0 := by
  subst x
  rw [X.transverseAt_iff_form hf ξ rfl hv]
  refine forall_congr' fun h => imp_congr (forall_congr' fun i => ?_) Iff.rfl
  have hz : constantCoeff (ξ.eval fun y => f i y / X.coord y k ^ d) = 0 := by
    rw [← Aug.res_series, ξ.res_eval, hx i, zero_div]
  simp only [← ξ.form_coord (hf i) hk, MultiDual.coeff_linear_mul, hz, zero_mul, zero_add,
    map_pow, ξ.constantCoeff_coord]
  simp_rw [mul_left_comm (h _) (X.coord ξ.base k ^ d)]
  rw [← Finset.mul_sum, mul_eq_zero_iff_left (pow_ne_zero _ hk)]

end SAV.AV
