module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticBoostWalks
public import OAI.NumberTheory.Transcendence.Arcs.DiskParam

/-!
# Circular boost increments over the upper half-plane

A real special-linear frame is incremented along an analytic disk. Its
complex matrix representation follows the circular exponential with
determinant one. The explicit coefficient formulas track the orbit height.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.Analysis
open Filter
open scoped MatrixGroups UpperHalfPlane Topology

open UpperHalfPlane SL2 Matrix
open scoped ComplexConjugate

/-! ### Coordinates -/

variable (γ : SL(2, ℝ))

/-- Point height. -/
def orbitHeight : ℝ := (dimerOrbitPoint γ).im

theorem orbitHeight_pos : 0 < orbitHeight γ := im_pos _

def orbitDenominator : ℂ := alpha γ - conj (beta γ)

private theorem denom_basepoint : denom γ I = orbitDenominator γ := by
  apply Complex.ext <;> simp [denom, orbitDenominator, alpha_re, alpha_im, beta_re, beta_im] <;> ring

theorem orbitDenominator_ne_zero : orbitDenominator γ ≠ 0 := denom_basepoint γ ▸ denom_ne_zero γ I

private theorem coe_smul_eq_num_div_denom (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) = num γ τ / denom γ τ :=
  coe_specialLinearGroup_apply γ τ

theorem coe_dimerOrbitPoint :
    (dimerOrbitPoint γ : ℂ) = Complex.I * (alpha γ + conj (beta γ)) / orbitDenominator γ := by
  rw [dimerOrbitPoint, coe_smul_eq_num_div_denom, denom_basepoint]
  congr 1
  apply Complex.ext <;> simp [num, alpha_re, alpha_im, beta_re, beta_im] <;> ring

theorem orbitHeight_eq : orbitHeight γ = 1 / ‖orbitDenominator γ‖ ^ 2 := by
  rw [← denom_basepoint, Complex.sq_norm]
  simpa using! im_smul_eq_div_normSq γ I

theorem norm_alpha_eq :
    ‖alpha γ‖ = ‖(dimerOrbitPoint γ : ℂ) + Complex.I‖ * ‖orbitDenominator γ‖ / 2 := by
  have e : ((dimerOrbitPoint γ : ℂ) + Complex.I) * orbitDenominator γ = alpha γ * 2 * Complex.I := by
    rw [coe_dimerOrbitPoint, add_mul, div_mul_cancel₀ _ (orbitDenominator_ne_zero γ), orbitDenominator]
    ring
  rw [← norm_mul, e]
  simp

theorem alpha_one : alpha 1 = 1 := by
  apply Complex.ext <;> norm_num [alpha_re, alpha_im]

theorem alpha_inv : alpha γ⁻¹ = conj (alpha γ) := by
  apply Complex.ext <;> simp [alpha_re, alpha_im, adjugate_fin_two] <;> ring

theorem dimerFrameRepresentation_eq :
    dimerFrameRepresentation γ = !![conj (alpha γ), -conj (beta γ); -beta γ, alpha γ] := by
  rw [dimerFrameRepresentation_apply]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp only [mul_apply, Fin.sum_univ_two]
    apply Complex.ext <;>
      simp [inverseDimerBasis, dimerBasis,
        alpha_re, alpha_im, beta_re, beta_im] <;>
      ring

theorem norm_dimerFrameRepresentation_entry_le (i j) : ‖dimerFrameRepresentation γ i j‖ ≤ ‖alpha γ‖ := by
  rw [dimerFrameRepresentation_eq]
  fin_cases i <;> fin_cases j <;> simp [(norm_beta_lt_alpha γ).le]

/-! ### Disk -/

private theorem analytic_point_disk {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (fun w => (dimerOrbitPoint (disk (conj w)) : ℂ)) z := by
  have hn : 1 - z ≠ 0 := sub_ne_zero.mpr fun h => by rw [← h, norm_one] at hz; exact lt_irrefl _ hz
  have ha : AnalyticAt ℂ (fun w => Complex.I * (1 + w) / (1 - w)) z :=
    (analyticAt_const.mul (analyticAt_const.add analyticAt_id)).div
      (analyticAt_const.sub analyticAt_id) hn
  apply ha.congr
  filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hz] with w hw
  have hw' : ‖conj w‖ < 1 := by simpa
  have hb : conj (beta (disk (conj w))) = alpha (disk (conj w)) * w := by
    rw [beta_disk hw', map_mul, starRingEnd_self_apply, alpha_disk hw', Complex.conj_ofReal]
  rw [coe_dimerOrbitPoint, orbitDenominator, hb, ← mul_div_mul_left _ _ (alpha_ne_zero (disk (conj w)))]
  congr 1 <;> ring

variable (δ : ℝ)

def boostDiskParameter (z : ℂ) : ℂ := -(Real.tanh δ : ℂ) * z

theorem norm_boostDiskParameter_lt_one {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖boostDiskParameter δ z‖ < 1 := by
  rw [boostDiskParameter, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans_lt (Real.abs_tanh_lt_one δ)

def realBoost (z : ℂ) : SL(2, ℝ) :=
  disk (conj (boostDiskParameter δ z))

def boostStep (stepSize : ℝ) (g : SL(2, ℝ)) (ζ : Circle) : SL(2, ℝ) :=
  g * realBoost stepSize ζ

theorem mul_boostStep (g ζ) : γ * boostStep δ g ζ = boostStep δ (γ * g) ζ :=
  (mul_assoc ..).symm

theorem boostStep_disk :
    ∃ t : ℂ → ℍ, AnalyticOnNhd ℂ (fun z => (t z : ℂ)) (Metric.closedBall 0 1) ∧
      t 0 = dimerOrbitPoint γ ∧ ∀ ζ : Circle, t ζ = dimerOrbitPoint (boostStep δ γ ζ) := by
  refine ⟨fun z => γ • dimerOrbitPoint (realBoost δ z), ?_, by simp [realBoost, dimerOrbitPoint, boostDiskParameter],
    fun ζ => (mul_smul ..).symm⟩
  intro z hz
  have ha : AnalyticAt ℂ (fun w => (dimerOrbitPoint (realBoost δ w) : ℂ)) z :=
    (analytic_point_disk (norm_boostDiskParameter_lt_one δ (by simpa using hz))).comp
      (show AnalyticAt ℂ (boostDiskParameter δ) z from analyticAt_const.mul analyticAt_id)
  simp only [coe_smul_eq_num_div_denom γ, num, denom]
  exact ((analyticAt_const.mul ha).add analyticAt_const).div
    ((analyticAt_const.mul ha).add analyticAt_const) (denom_ne_zero _ _)

theorem continuous_boostStep : Continuous (boostStep δ γ) := by
  apply continuous_const.mul
  rw [continuous_iff_continuousAt]
  intro ζ
  have hc : Continuous (fun z : Circle => conj (boostDiskParameter δ z)) := by unfold boostDiskParameter; fun_prop
  exact (continuousAt_disk (by simpa using norm_boostDiskParameter_lt_one δ (Circle.norm_coe ζ).le)).comp
    hc.continuousAt

/-! ### Step formulas -/

variable (ζ : Circle)

theorem alpha_realBoost : alpha (realBoost δ ζ) = Real.cosh δ := by
  have hp := Real.cosh_pos δ
  rw [realBoost, alpha_disk (by rw [Complex.norm_conj]; exact norm_boostDiskParameter_lt_one δ (by simp))]
  congr 1
  rw [Complex.norm_conj, boostDiskParameter, norm_mul, Circle.norm_coe, mul_one,
    norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.tanh_eq_sinh_div_cosh,
    div_pow, one_sub_div (pow_ne_zero _ hp.ne'), Real.cosh_sq_sub_sinh_sq,
    one_div, Real.sqrt_inv, Real.sqrt_sq hp.le, inv_inv]

theorem beta_realBoost : beta (realBoost δ ζ) = -(Real.sinh δ : ℂ) * conj (ζ : ℂ) := by
  have hp : (Real.cosh δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos δ).ne'
  calc
    _ = alpha (realBoost δ ζ) * conj (boostDiskParameter δ ζ) :=
      beta_disk (by rw [Complex.norm_conj]; exact norm_boostDiskParameter_lt_one δ (by simp))
    _ = _ := by
      rw [alpha_realBoost, boostDiskParameter, map_mul, map_neg, Complex.conj_ofReal,
        Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]
      field_simp

theorem dimerFrameRepresentation_boostStep : dimerFrameRepresentation (boostStep δ γ ζ) = dimerFrameRepresentation γ * (boost δ ζ).val := by
  rw [boostStep, map_mul, dimerFrameRepresentation_eq (realBoost ..), beta_realBoost, alpha_realBoost, val_boost]
  simp only [map_mul, map_neg, Complex.conj_ofReal, starRingEnd_self_apply, neg_mul, neg_neg]

/-- Linear modulation by the direction. -/
def boostCoefficient (a b : ℂ) (z : ℂ) : ℂ :=
  Real.cosh δ * a + Real.sinh δ * b * z

theorem alpha_boostStep :
    alpha (boostStep δ γ ζ) = boostCoefficient δ (alpha γ) (-beta γ) ζ := by
  rw [boostStep, alpha_mul, alpha_realBoost, beta_realBoost, map_mul, map_neg, Complex.conj_ofReal,
    starRingEnd_self_apply, boostCoefficient]
  ring

theorem orbitDenominator_boostStep :
    orbitDenominator (boostStep δ γ ζ) = boostCoefficient δ (orbitDenominator γ) (conj (orbitDenominator γ)) ζ := by
  unfold orbitDenominator
  rw [alpha_boostStep, boostStep, beta_mul, alpha_realBoost, beta_realBoost]
  unfold boostCoefficient
  simp only [map_sub, map_add, map_mul, map_neg, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

theorem continuous_orbitHeight : Continuous orbitHeight := by
  simp only [show orbitHeight = fun g => 1 / ‖orbitDenominator g‖ ^ 2 from funext orbitHeight_eq]
  have hc : Continuous orbitDenominator :=
    continuous_alpha.sub (Complex.continuous_conj.comp continuous_beta)
  exact continuous_const.div (hc.norm.pow 2)
    (fun g => pow_ne_zero _ (norm_ne_zero_iff.mpr (orbitDenominator_ne_zero g)))

end OAI.NumberTheory.Transcendence.IteratedPeriods
