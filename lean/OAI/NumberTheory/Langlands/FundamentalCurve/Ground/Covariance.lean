module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Test
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Geometry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.LambdaRules
import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Measure

/-!
# Covariance for the contact test

Formula `fc:gates:covariance`. We rebase everything to the duration
at both poses one.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open _root_.MeasureTheory TimeGroup
open scoped ENNReal NNReal

variable {G : Ground} (b : Pattern G.Z)

/-- Duration at both poses one, the integral against the contact measure. -/
def duration (G : Ground) (b : Pattern G.Z) (χ : G.Pt) : ℝ≥0∞ :=
  ∫⁻ d, ENNReal.ofReal (b d) ∂G.contact χ

theorem D_eq (x y : G.Z) :
    G.D b x y = G.duration (b.shift x y) := by
  ext χ
  simp only [D, duration, Pattern.shift_apply, ENNReal.ofReal_mul (scale_pos _).le,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem D_one : G.D b 1 1 = G.duration b := by simp [D_eq]

theorem D_shift (u v x y) :
    G.D (b.shift u v) x y = G.D b (u * x) (v * y) := by
  rw [D_eq, D_eq, b.shift_mul]

theorem duration_mono {a b : Pattern G.Z} (h : ∀ z, a z ≤ b z) (χ) :
    G.duration a χ ≤ G.duration b χ :=
  lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (h _)

@[simp]
theorem duration_zero (χ : G.Pt) : G.duration 0 χ = 0 := by simp [duration]

theorem duration_add (a b : Pattern G.Z) (χ) :
    G.duration (a + b) χ = G.duration a χ + G.duration b χ := by
  simp only [duration, Pattern.add_apply, ENNReal.ofReal_add (a.nonneg _) (b.nonneg _)]
  exact lintegral_add_left a.measurable.ennreal_ofReal _

theorem duration_smul (r : ℝ≥0) (χ) :
    G.duration (r • b) χ = r * G.duration b χ := by
  simp only [duration, Pattern.smul_apply, ENNReal.ofReal_mul r.coe_nonneg]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_coe_nnreal]

theorem D_add (a b : Pattern G.Z) (x y χ) :
    G.D (a + b) x y χ = G.D a x y χ + G.D b x y χ := by
  rw [D_eq, D_eq, D_eq, Pattern.shift, Pattern.twist_add, duration_add]
  rfl

theorem D_smul (r : ℝ≥0) (x y χ) :
    G.D (r • b) x y χ = r * G.D b x y χ := by
  rw [D_eq, D_eq, Pattern.shift, Pattern.twist_smul, duration_smul]
  rfl

variable [G.LambdaRules]

theorem duration_finite (hb : 1 ∉ b.carrier) (χ) : G.duration b χ ≠ ∞ :=
  b.lintegral_ne_top (LambdaRules.finite χ b.isCompact hb)

theorem D_finite {x y} (hb : x / y ∉ b.carrier) (χ) : G.D b x y χ ≠ ∞ := by
  rw [D_eq]
  exact duration_finite _ (by simpa) χ

theorem duration_flip : G.duration b.flip = G.duration b := by
  funext χ
  simp only [duration, Pattern.flip_apply, ENNReal.ofReal_mul (scale_pos _).le]
  exact LambdaRules.symmetry χ b.measurable.ennreal_ofReal

theorem D_flip (x y) : G.D b.flip x y = G.D b y x := by
  rw [D_eq, ← Pattern.flip_shift, duration_flip, D_eq]

theorem D_diag (z χ) :
    G.D b z z χ = ENNReal.ofReal (scale z) * G.duration b (z • χ) := by
  unfold D duration
  rw [← LambdaRules.conj χ z, lintegral_map b.measurable.ennreal_ofReal (by fun_prop)]

theorem D_right (x y z χ) :
    G.D b (x * z) (y * z) χ = ENNReal.ofReal (scale z) * G.D b x y (z • χ) := by
  rw [← D_shift, D_diag, D_eq]

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground
