module
public import OAI.Yamabe.TorusCap.DiskBundle.Coframe
public import OAI.Yamabe.Localization.CoreChartDef
public import OAI.Yamabe.Localization.QuaternionOffsets

namespace OAI

/-!
# Lines and spin path in physical coordinates
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace Yamabe.Localization.InitialSolution.Canonical

open Monopole Manifolds TorusCap Holonomy
open scoped Yamabe.NormedInstances Real

section
variable (M : TangentialFrame)

/-- Half first angular coordinate on physical chart. -/
def d : E4 →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ ∘L M.symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.snd ℝ ℂ (ℝ × ℝ) ∘L channels.toContinuousLinearMap

lemma d_apply (w : E4) :
    d M w = (M.symm (channels w).2).1 := rfl

/-- Core longitude with coordinate velocity `(2*v₁,v₂)` on CoreTorus. -/
def line (v : ℝ × ℝ) : ℝ →L[ℝ] E4 :=
  ContinuousLinearMap.smulRight (.id ℝ ℝ) (channels.symm (0, M v))

lemma line_channels (v : ℝ × ℝ) (t : ℝ) :
    channels (line M v t) = (0, M (t • v)) := by
  simp [line]

lemma line_normal (v : ℝ × ℝ) (t : ℝ) :
    (channels (line M v t)).1 = 0 := by rw [line_channels]

lemma d_line (v : ℝ × ℝ) (t : ℝ) :
    d M (line M v t) = t * v.1 := by
  rw [d_apply, line_channels]
  exact congrArg Prod.fst (M.symm_apply_apply (t • v))

lemma coreMap_line (v : ℝ × ℝ) (t : ℝ) :
    coreMap M (line M v t) = DiskBundle.core ((2 * (t * v.1) : ℝ), (t * v.2 : ℝ)) := by
  rw [coreMap, line_channels]
  dsimp only
  rw [M.symm_apply_apply]
  simp [coreRaw, DiskBundle.core, clip]

lemma loop_A : DiskBundle.core ∘ CoreTorus.loopA = coreMap M ∘ line M (1 / 2, 0) := by
  funext t
  rw [Function.comp_apply, Function.comp_apply, coreMap_line]
  dsimp only
  rw [show 2 * (t * (1 / 2)) = t by ring]
  simp [CoreTorus.loopA]

lemma loop_B : DiskBundle.core ∘ CoreTorus.loopB = coreMap M ∘ line M (0, 1) := by
  funext t
  rw [Function.comp_apply, Function.comp_apply, coreMap_line]
  simp [CoreTorus.loopB]

end

/-- Spin path representing `rot01` (d in turns) composed with S. -/
def twist (s : ℝ) : Spin4 :=
  (Sp1.diag (Circle.exp (-π * s)), Sp1.diag (Circle.exp (π * s))) * switch

lemma twist_zero : twist 0 = switch := by simp [twist]

lemma continuous_twist : Continuous twist := by
  unfold twist
  exact ((Sp1.continuous_diag.comp (by fun_prop)).prodMk
    (Sp1.continuous_diag.comp (by fun_prop))).mul continuous_const

lemma twist_half_pos :
    (twist (1 / 2)).1 = (-Sp1.i) * switch.1 := by
  change Sp1.diag (Circle.exp _) * _ = _
  congr 1
  apply Sp1.ext
  rw [Sp1.coe_diag, Circle.coe_exp, show -π * (1 / 2) = -π / 2 by ring,
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.exp_neg_pi_div_two_mul_I]
  ext <;> simp [ImaginaryQuaternion.Z]

/-- Sheet conjugated by positive-spin projection. -/
def flipped (s : ℝ) (n : Fin 3) : Sp1 :=
  (twist s).1 * CoveringGaugeGroup.pr n sheet * (twist s).1⁻¹

lemma continuous_flipped : Continuous flipped :=
  continuous_pi (fun _ =>
    (continuous_twist.fst.mul continuous_const).mul continuous_twist.fst.inv)

lemma flipped_zero (n : Fin 3) :
    flipped 0 n = ![-1, -Sp1.j, -Sp1.j] n := by
  rw [flipped, twist_zero, mul_inv_eq_iff_eq_mul]
  fin_cases n
  · change switch.1 * -1 = -1 * switch.1
    rw [mul_neg, neg_mul, mul_one, one_mul]
  · exact switch_mul_i
  · exact switch_mul_i

lemma flipped_half (n : Fin 3) :
    flipped (1 / 2) n = ![1, -1, -1] n * flipped 0 n := by
  have h : flipped (1 / 2) n =
      (-Sp1.i) * flipped 0 n * (-Sp1.i)⁻¹ := by
    unfold flipped
    rw [twist_half_pos, twist_zero]
    simp only [mul_inv_rev, mul_assoc]
  rw [h, flipped_zero, mul_inv_eq_iff_eq_mul]
  fin_cases n <;> ext <;> simp [ImaginaryQuaternion.Z, ImaginaryQuaternion.Y]

private lemma cover_rot01 (s : ℝ) (x : E4) :
    SO4.val (Spin4.coverHom
      (Sp1.diag (Circle.exp (-π * s)), Sp1.diag (Circle.exp (π * s)))) x =
      rot01 s x := by
  rw [neg_mul, Circle.exp_neg, map_inv, rot01_apply, rotCos, rotSin,
    AddCircle.toCircle_apply_mk, div_one,
    show 2 * π * s = π * s + π * s by ring, Circle.exp_add]
  generalize Circle.exp (π * s) = z
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  apply E4.quat.injective
  rw [Spin4.quat_coverHom]
  dsimp only
  rw [Sp1.coe_inv, star_star]
  ext <;> simp
  · ring
  · ring
  · linear_combination x 2 * h
  · linear_combination -x 3 * h

lemma val_twist (s : ℝ) (x : E4) :
    SO4.val (Spin4.coverHom (twist s)) x =
      rot01 s (E4.mk (-x 0) (x 2) (x 1) (x 3)) := by
  rw [twist, map_mul, map_mul, ← cover_rot01, ← val_switch]
  rfl

end Yamabe.Localization.InitialSolution.Canonical

end

end OAI
