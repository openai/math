module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OAI.Yamabe.Monopole.CalibrationProjection

namespace OAI

/-!
# The curvature prescription and square completion

Algebra independent of Matter, in the space of self-dual triples.
-/

/-!
## Scalar regularization for the length penalty

Near the singular pair we need to add to the potential a positive
multiple of the **length** of the H moment. This is implemented through
the curvature on H; we multiply the moment by a stiffness growing like
the inverse length, with an ε-regularization at 0. This file records
properties of the multiplier for use in the prescription.
-/

set_option autoImplicit false

public noncomputable section
namespace Yamabe.Monopole.Calibration.Construction
open scoped ContDiff

/-- Smoothly bounded substitute for exp(−t). -/
def tolerance (t : ℝ) : ℝ := (1 + Real.exp t)⁻¹

theorem tolerance_pos (t : ℝ) : 0 < tolerance t := by
  unfold tolerance
  positivity

theorem tolerance_le_one (t : ℝ) : tolerance t ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.exp_pos _).le)

theorem tolerance_le (t : ℝ) : tolerance t ≤ Real.exp (-t) := by
  rw [tolerance, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (le_add_of_nonneg_left zero_le_one)

theorem contDiff_tolerance : ContDiff ℝ ∞ tolerance := by
  unfold tolerance
  exact (contDiff_const.add Real.contDiff_exp).inv (fun _ ↦ by positivity)

/-- Multiplier for the H moment. The last argument is its squared norm. -/
def stiffness (p ε h χ q : ℝ) : ℝ :=
  1000*h^2 + p^2*χ / Real.sqrt (p^2*q + ε^2)

theorem stiffness_zero (p ε h q : ℝ) :
    stiffness p ε h 0 q = 1000*h^2 := by simp [stiffness]

theorem contDiff_stiffness {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ) {ε h χ q : E → ℝ} (de : ContDiff ℝ ∞ ε) (dh : ContDiff ℝ ∞ h)
    (dχ : ContDiff ℝ ∞ χ) (dq : ContDiff ℝ ∞ q)
    (he : ∀ x, 0 < ε x) (hq : ∀ x, 0 ≤ q x) :
    ContDiff ℝ ∞ (fun x ↦ stiffness p (ε x) (h x) (χ x) (q x)) := by
  have hp (x : E) : 0 < p^2*q x + ε x^2 := by
    have := hq x
    have := he x
    positivity
  exact (contDiff_const.mul (dh.pow 2)).add ((contDiff_const.mul dχ).div
    (((contDiff_const.mul dq).add (de.pow 2)).sqrt (fun x ↦ (hp x).ne'))
    (fun x ↦ (Real.sqrt_pos.2 (hp x)).ne'))

variable {p ε h χ : ℝ}

theorem one_le_stiffness (hh : 1 ≤ h) (hχ : 0 ≤ χ) (p ε q : ℝ) :
    1 ≤ stiffness p ε h χ q :=
  le_add_of_le_of_nonneg
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hh))
    (by positivity)

private theorem bounds (p : ℝ) (he : 0 < ε) (y : ℝ) :
    let r := Real.sqrt (p^2*y^2 + ε^2)
    p*y ≤ r ∧ 0 < r ∧ (p*y - ε)*r ≤ p^2*y^2 := by
  intro r
  have rp : 0 < r := by dsimp [r]; positivity
  have sq : r^2 = p^2*y^2 + ε^2 := Real.sq_sqrt (by positivity)
  have yr : p*y ≤ r := by
    apply le_of_sq_le_sq _ rp.le
    rw [sq, mul_pow]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have er : ε ≤ r := by
    apply le_of_sq_le_sq _ rp.le
    rw [sq]
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨yr, rp, ?_⟩
  linear_combination r*yr + ε*er + sq

theorem stiffness_lower (p h y : ℝ) (he : 0 < ε) (hχ : 0 ≤ χ) :
    1000*h^2*y^2 + p*χ*y - ε*χ ≤ stiffness p ε h χ (y^2) * y^2 := by
  obtain ⟨_, hr, hl⟩ := bounds p he y
  rw [stiffness, add_mul, add_sub_assoc, add_le_add_iff_left,
    div_mul_eq_mul_div, le_div_iff₀ hr]
  linear_combination χ * hl

theorem stiffness_upper (hp : 0 ≤ p) (he : 0 < ε) (hχ : 0 ≤ χ) (hχ' : χ ≤ 1)
    (h y : ℝ) :
    stiffness p ε h χ (y^2) * y ≤ 1000*h^2*y + p := by
  obtain ⟨hy, hr, _⟩ := bounds p he y
  rw [stiffness, add_mul, add_le_add_iff_left, div_mul_eq_mul_div,
    div_le_iff₀ hr]
  linear_combination p*χ*hy + p*Real.sqrt (p^2*y^2+ε^2)*hχ'

end Yamabe.Monopole.Calibration.Construction

end

/-! ## Potential -/

noncomputable section
namespace Yamabe.Monopole.Calibration.Construction
open DualityComponents
open scoped RealInnerProductSpace

@[expose] public section

/-- Potential before high-penalty terms. Arguments:
* spinor norm;
* moment;
* grading extension value.
-/
def core (x : ℝ) (m : DualityComponents GaugeAlgebra) (J : GaugeAlgebra) : ℝ :=
  1 - 2*x^2 + 2*⟪GaugeAlgebra.partH J, m 0⟫ + ‖partB m 0‖^2

/-- Penalize all but the first coordinate of the B moment; χ adds
a length cost on H to help at the singular orbits. -/
def penalty (m : DualityComponents GaugeAlgebra) (χ : ℝ) : ℝ :=
  ‖crossPart (partB m)‖^2 + ‖partH m‖^2 + χ * ‖partH m‖

theorem penalty_nonneg (m : DualityComponents GaugeAlgebra) {χ : ℝ} (hχ : 0 ≤ χ) :
    0 ≤ penalty m χ := by
  unfold penalty
  positivity

/-- Terms reserved for the sharp torsion calculation. -/
def reserve (h : ℝ) (m : DualityComponents GaugeAlgebra) : ℝ :=
  0.9*h^2*‖crossPart (partB m)‖^2 + 300*h^2*‖partH m‖^2

theorem reserve_nonneg (h : ℝ) (m : DualityComponents GaugeAlgebra) : 0 ≤ reserve h m := by
  unfold reserve
  positivity

/-- Prescription for the full self-dual curvature. -/
def prescribe (p ε h : ℝ) (m : DualityComponents GaugeAlgebra) (J : GaugeAlgebra) (χ : ℝ) :
    DualityComponents GaugeAlgebra :=
  up h (partB m) +
    (DualityComponents.single 0 (GaugeAlgebra.partH J) + stiffness p ε h χ (‖partH m‖^2) • partH m)

theorem partB_prescribe (p ε h : ℝ) (m : DualityComponents GaugeAlgebra) (J : GaugeAlgebra) (χ : ℝ) :
    partB (prescribe p ε h m J χ) = up h (partB m) := by
  simp [prescribe, partB_up]

theorem partH_prescribe (p ε h : ℝ) (m : DualityComponents GaugeAlgebra) (J : GaugeAlgebra) (χ : ℝ) :
    partH (prescribe p ε h m J χ) =
      DualityComponents.single 0 (GaugeAlgebra.partH J) + stiffness p ε h χ (‖partH m‖^2) • partH m := by
  simp [prescribe, partH_up]

theorem prescribe_grade (p ε h : ℝ) (J : GaugeAlgebra) (χ : ℝ) :
    prescribe p ε h (DualityComponents.single 0 (GaugeAlgebra.partB J)) J χ = DualityComponents.single 0 J := by
  simp only [prescribe, partB_single, GaugeAlgebra.partB_partB, up_single_zero,
    partH_single, GaugeAlgebra.partH_partB, map_zero, smul_zero, add_zero]
  rw [← map_add, GaugeAlgebra.parts.add]

end

variable {p ε h χ : ℝ}

private theorem norm_up_sq_le (hh : 1 ≤ h) (y : DualityComponents GaugeAlgebra) :
    ‖up h y‖^2 ≤ h^2 * ‖y‖^2 := by
  rw [norm_up_sq, ← cut_norm_sq_add y, mul_add]
  exact add_le_add_left (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hh)) _

private theorem norm_up_le (hh : 1 ≤ h) (y : DualityComponents GaugeAlgebra) :
    ‖up h y‖ ≤ h * ‖y‖ := by
  have : 0 ≤ h := zero_le_one.trans hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact norm_up_sq_le hh y

private theorem inner_up_ge (hh : 1 ≤ h) (y : DualityComponents GaugeAlgebra) :
    ‖y‖^2 ≤ ⟪up h y, y⟫ := by
  rw [inner_up_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    ← cut_norm_sq_add]
  exact add_le_add_right (le_mul_of_one_le_left (sq_nonneg _) hh) _

/-- Growth, including uniformity down to arbitrarily small ε. -/
public theorem norm_prescribe (hp : 0 ≤ p) (he : 0 < ε) (hh : 1 ≤ h)
    (hχ : 0 ≤ χ) (hχ' : χ ≤ 1) (m : DualityComponents GaugeAlgebra) (J : GaugeAlgebra) :
    ‖prescribe p ε h m J χ‖ ≤ ‖J‖ + p + (h + 1000*h^2) * ‖m‖ := by
  have hh₀ : 0 ≤ h := zero_le_one.trans hh
  unfold prescribe
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_up_le hh _) (norm_add_le _ _)).trans ?_
  rw [norm_single, norm_smul_of_nonneg
    (zero_le_one.trans (one_le_stiffness hh hχ p ε _))]
  linear_combination
    stiffness_upper hp he hχ hχ' h ‖partH m‖ +
    GaugeAlgebra.parts.norm_right_le J + h*DualityComponents.parts.norm_left_le m +
    1000*h^2 * DualityComponents.parts.norm_right_le m

private theorem pairing_grade (m : DualityComponents GaugeAlgebra) (J : GaugeAlgebra) :
    ⟪DualityComponents.single 0 (GaugeAlgebra.partH J), partH m⟫ = ⟪GaugeAlgebra.partH J, m 0⟫ := by
  rw [inner_single_left, partH_apply, ← GaugeAlgebra.parts.adj_right, GaugeAlgebra.partH_partH]

/-- Pairing estimate for coercivity. -/
public theorem inner_prescribe (hh : 1 ≤ h) (hχ : 0 ≤ χ) (p ε : ℝ)
    (m : DualityComponents GaugeAlgebra) (J : GaugeAlgebra) :
    ‖m‖^2 / 2 - ‖J‖^2 / 2 ≤ ⟪prescribe p ε h m J χ, m⟫ := by
  rw [← DualityComponents.parts.inner_add, partB_prescribe, partH_prescribe, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, ← DualityComponents.parts.norm_sq_add m]
  have hj := sq_nonneg ‖DualityComponents.single 0 (GaugeAlgebra.partH J) + partH m‖
  rw [norm_add_sq_real, norm_single] at hj
  have hj' := pow_le_pow_left₀ (norm_nonneg _) (GaugeAlgebra.parts.norm_right_le J) 2
  linear_combination
    inner_up_ge hh (partB m) +
    ‖partH m‖^2 * one_le_stiffness hh hχ p ε (‖partH m‖^2) +
    hj/2 + hj'/2 + sq_nonneg ‖partB m‖ / 2

/-! ## Potential estimate -/

/-- Estimate paying for an arbitrary curvature on H by charging its
deviation from the prescription. -/
private theorem residual (hh : 1 ≤ h) (f r y : DualityComponents GaugeAlgebra) :
    2*⟪r, up h y⟫ - h^2*‖y‖^2 ≤
      2*⟪f, up h y⟫ + ‖f - r‖^2 := by
  have hn := sq_nonneg ‖(f - r) + up h y‖
  rw [norm_add_sq_real, inner_sub_left] at hn
  linear_combination hn + norm_up_sq_le hh y

/-- Scalar inequality collecting the y terms. -/
private theorem coeff (hh : 1 ≤ h) (hp : p ≤ 0.1*h^2)
    (he : 0 < ε) (hχ : 0 ≤ χ) (y : ℝ) :
    (p + 301*h^2)*y^2 + p*χ*y ≤
      2*stiffness p ε h χ (y^2)*y^2 + ε*χ := by
  have hs := zero_le_one.trans (one_le_stiffness hh hχ p ε (y^2))
  linear_combination stiffness_lower p h y he hχ + y^2*hs + y^2*hp +
    698.9*h^2 * sq_nonneg y

private theorem H_main (hh : 1 ≤ h) (hχ : 0 ≤ χ) (p ε : ℝ)
    (m : DualityComponents GaugeAlgebra) (J : GaugeAlgebra) :
    ⟪GaugeAlgebra.partH J, m 0⟫ + stiffness p ε h χ (‖partH m‖^2)*‖partH m‖^2 ≤
      ⟪partH (prescribe p ε h m J χ), up h (partH m)⟫ := by
  rw [partH_prescribe, inner_add_left, ← adj_up, up_single_zero, pairing_grade,
    real_inner_smul_left, ← adj_up]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (inner_up_ge hh _)
    (zero_le_one.trans (one_le_stiffness hh hχ p ε _))) _

private theorem on_H (hh : 1 ≤ h) (hp : p ≤ 0.1*h^2)
    (he : 0 < ε) (hχ : 0 ≤ χ) (m : DualityComponents GaugeAlgebra) (J : GaugeAlgebra) (F : DualityComponents GaugeAlgebra) :
    2*⟪GaugeAlgebra.partH J, m 0⟫ + (p + 300*h^2)*‖partH m‖^2 + p*χ*‖partH m‖ ≤
      2*⟪partH F, up h (partH m)⟫ +
        ‖partH (F - prescribe p ε h m J χ)‖^2 + ε*χ := by
  rw [map_sub]
  linear_combination
    residual hh (partH F) (partH (prescribe p ε h m J χ)) (partH m) +
    2 * H_main hh hχ p ε m J +
    coeff hh hp he hχ ‖partH m‖

private theorem on_B (hp : p ≤ 0.1*h^2) (ε χ : ℝ)
    (m : DualityComponents GaugeAlgebra) (J : GaugeAlgebra) (F : DualityComponents GaugeAlgebra) :
    ‖partB m 0‖^2 + (p + 0.9*h^2)*‖crossPart (partB m)‖^2 ≤
      2*⟪partB F, up h (partB m)⟫ - ‖partB F‖^2 +
        ‖partB (F - prescribe p ε h m J χ)‖^2 := by
  rw [map_sub, partB_prescribe, norm_sub_sq_real, norm_up_sq]
  linear_combination ‖crossPart (partB m)‖^2 * hp

/-- Potential estimate with residual. The length penalty is paid for up
to a loss εχ; the hypothesis on p leaves room for the sharp reserve. -/
public theorem potential (hh : 1 ≤ h) (hp : p ≤ 0.1*h^2)
    (he : 0 < ε) (hχ : 0 ≤ χ) (x : ℝ) (m : DualityComponents GaugeAlgebra) (J : GaugeAlgebra) (F : DualityComponents GaugeAlgebra) :
    core x m J + p * penalty m χ + reserve h m ≤
      1 - 2*x^2 + 2*⟪up h F, m⟫ - ‖partB F‖^2 +
        ‖F - prescribe p ε h m J χ‖^2 + ε*χ := by
  rw [adj_up, ← DualityComponents.parts.inner_add, partB_up, partH_up,
    ← DualityComponents.parts.norm_sq_add (F - _)]
  unfold core penalty reserve
  linear_combination on_B hp ε χ m J F + on_H hh hp he hχ m J F

/-! ## Supplementary formulas -/

private theorem accounting (x : ℝ) (m : DualityComponents GaugeAlgebra) (J : GaugeAlgebra) (χ : ℝ) :
    core x m J + penalty m χ =
      1 - 2*x^2 + ‖m‖^2 + 2*⟪GaugeAlgebra.partH J, m 0⟫ + χ * ‖partH m‖ := by
  rw [core, penalty, ← DualityComponents.parts.norm_sq_add m, ← cut_norm_sq_add (partB m)]
  ring

/-- If penalized terms vanish then the moment is real and supported
on B, and the core takes its uncorrected form. -/
public theorem penalty_eq_zero {m : DualityComponents GaugeAlgebra} (hχ : 0 ≤ χ)
    (hp : penalty m χ = 0)
    (x : ℝ) (J : GaugeAlgebra) :
    m = DualityComponents.single 0 (m 0) ∧ GaugeAlgebra.partB (m 0) = m 0 ∧
      core x m J = 1 - 2*x^2 + ‖m 0‖^2 := by
  have h : crossPart (partB m) = 0 ∧ partH m = 0 := by
    replace hp := ((add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp hp).1
    rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at hp
    simpa using hp
  have hb : partB m = m := by
    simpa only [h.2, add_zero] using DualityComponents.parts.add m
  have hc : crossPart m = 0 := by simpa only [hb] using h.1
  refine ⟨?_, congrArg (DualityComponents.proj 0) hb, ?_⟩
  · simpa only [hc, add_zero, realPart_eq] using (cuts.add m).symm
  · rw [core, hb, GaugeAlgebra.parts.adj_right, ← partH_apply, h.2]
    simp

/-- At large radius x (where grading is off),
moment coercivity suffices with unit penalty. -/
public theorem core_far {m : DualityComponents GaugeAlgebra} {a x : ℝ} (ha : 0 < a) (hx : 1 ≤ x)
    (hfar : 3/a ≤ x) (hχ : 0 ≤ χ) (hm : a*x^2 ≤ ‖m‖) :
    (x+1)^2 ≤ core x m 0 + penalty m χ := by
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have h : 3*x ≤ ‖m‖ := by
    linear_combination x*((div_le_iff₀ ha).mp hfar) + hm
  rw [accounting, map_zero, inner_zero_left]
  linear_combination pow_le_pow_left₀ (by positivity) h 2 +
    ‖partH m‖*hχ + 2*x*hx + 4*sq_nonneg x

private theorem deviation (F : DualityComponents GaugeAlgebra) (J : GaugeAlgebra) :
    ‖partH F‖^2 = ‖GaugeAlgebra.partH J‖^2 + 2*⟪GaugeAlgebra.partH J, F 0 - J⟫ +
      ‖partH F - DualityComponents.single 0 (GaugeAlgebra.partH J)‖^2 := by
  rw [norm_sub_sq_real, real_inner_comm _ (partH F), pairing_grade,
    inner_sub_right, norm_single]
  have e : ⟪GaugeAlgebra.partH J, J⟫ = ‖GaugeAlgebra.partH J‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← GaugeAlgebra.parts.adj_right (GaugeAlgebra.partH J) J,
      GaugeAlgebra.partH_partH]
  rw [e]
  ring

/-- Secondary formula where the length cutoff vanishes. Linear term to
be identified using the normal grading and the auxiliary one-form. -/
public theorem secondary_formula (p ε h : ℝ) (m : DualityComponents GaugeAlgebra) (J : GaugeAlgebra) :
    ‖partH (prescribe p ε h m J 0)‖^2 = ‖GaugeAlgebra.partH J‖^2 +
      2*⟪GaugeAlgebra.partH J, prescribe p ε h m J 0 0 - J⟫ +
      (1000*h^2 * ‖partH m‖)^2 := by
  rw [deviation _ J, partH_prescribe, stiffness_zero, add_sub_cancel_left,
    norm_smul_of_nonneg (by positivity)]

end Yamabe.Monopole.Calibration.Construction

end

end OAI
