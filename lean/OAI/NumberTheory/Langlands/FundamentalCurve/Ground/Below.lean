module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Duration
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.SplitGeometry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Thin

/-!
# Smooth profile minorants

Used in horizon propagation. We include the case with a continuous
test profile as input. Also provides the approximation step for gate
lower bounds.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open Filter Pattern TimeGroup
open scoped ENNReal

variable {G : Ground} [G.LambdaRules] [CylRules G.K] {F : Pattern G.Z}
variable {a : G.Z} {χ : G.Pt} {v : ℝ≥0∞}

theorem exists_profile_below (h : Continuous F.height) (hv : v < G.duration F χ) :
    ∃ B : Pattern G.Z, B.IsProfile ∧ B.Margin F ∧
      1 ∉ B.carrier ∧ v < G.duration B χ := by
  obtain ⟨B, c, q, m, k⟩ := duration_below h canBlend_cyl hv
  exact ⟨B, ⟨c, q⟩, m, k⟩

theorem exists_profile_below_D (h : Continuous F.height) (hv : v < G.D F a 1 χ) :
    ∃ C : Pattern G.Z, C.IsProfile ∧ C.Margin F ∧ v < G.D C a 1 χ := by
  rw [D_eq] at hv
  obtain ⟨B, b, m, -, k⟩ := exists_profile_below (continuous_shift _ _ h) hv
  refine ⟨_, b.shift a⁻¹ 1, by simpa [← shift_mul] using m.shift a⁻¹ 1, ?_⟩
  simpa [D_eq, ← shift_mul]

/-- Erosion inequality with an arbitrarily thin first profile. -/
theorem exists_profile_thin (h : Continuous F.height) (hv : v < G.D F a 1 χ) :
    ∃ B : Pattern G.Z, B.IsProfile ∧ 1 ∉ B.carrier ∧ v < G.duration B χ ∧
      ∀ᶠ H in thin a, Guard H B F := by
  rw [D_eq] at hv
  obtain ⟨B, b, m, k, r⟩ := exists_profile_below (continuous_shift _ _ h) hv
  refine ⟨B, b, k, r, ?_⟩
  have g : Guard (single a 0) B F := by
    rintro x (rfl : x = a) y hy
    simp only [single_apply, NNReal.coe_zero, zero_add]
    exact (div_lt_iff₀' (scale_pos _)).mpr (by simpa using m y hy)
  obtain ⟨U, t⟩ := (single a 0).exists_tightens
  obtain ⟨n, gn⟩ := (g.eventually_left h t).exists
  have e := t.envelope n
  filter_upwards [thin_margin e.cutoff.continuous (e.margin.pos (x := a) rfl)] with H k
  exact gn.mono k.le le_rfl le_rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground
