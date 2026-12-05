module
public import OAI.Yamabe.TorusCap.ComplexAdjoint.CubicData
import OAI.Yamabe.TorusCap.LowModeAnalysis.Cubic
import OAI.Yamabe.TorusCap.ResonanceBasis
import OAI.Yamabe.Monopole.CharacterIdentities
import Mathlib.Tactic.Linarith

namespace OAI

/-!
# Weight support of the soft trilinear form

Expand the form in the root and matter coordinates. Testing torus
invariance on basis vectors shows that every monomial with nonvanishing
coefficient is balanced (total weight zero). Thus on inputs supported in a
closed weight halfspace only the zero face can contribute. The balanced
expansion is also used to identify the only monomial that could contribute
at a rank-one wall.
-/

noncomputable section
namespace Yamabe.TorusCap.ResonanceSupport

open Yamabe.Monopole

private def vec (a : Axis) : ComplexAdjoint :=
  ComplexAdjoint.ortho.symm (PiLp.single 2 a 1)

private theorem root_vec (a i : Axis) :
    ComplexAdjoint.root i (vec a) = if i = a then 1 else 0 := by
  rw [← ComplexAdjoint.ortho_apply, vec, LinearIsometryEquiv.apply_symm_apply]
  exact PiLp.single_apply ..

private theorem expandZ (z : ComplexAdjoint) :
    ∑ a, ComplexAdjoint.root a z • vec a = z := by
  apply ComplexAdjoint.ext
  intro i
  simp only [map_sum, map_smul, root_vec, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

public theorem expandW (w : Spinor) :
    ∑ b, w b • Spinor.basis b = w := by
  simpa only [Spinor.basis_repr, Spinor.vec_apply] using Spinor.basis.sum_repr w

public def coeff (a : Axis) (b c : Weight) : ℂ :=
  lowModeTrilinear (vec a) (Spinor.basis b) (Spinor.basis c)

public theorem tri_sum (z : ComplexAdjoint) (v w : Spinor) :
    lowModeTrilinear z v w = ∑ a, ∑ b, ∑ c, coeff a b c * ComplexAdjoint.root a z * v b * w c := by
  conv_lhs =>
    rw [← expandZ z, map_sum, sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs =>
    rw [← expandW v, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_lhs =>
    rw [← expandW w, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [map_smul, smul_apply, smul_eq_mul, coeff]
  ring

private theorem vec_gauge (d : DiagonalTorus) (a : Axis) :
    ComplexAdjoint.gauge (DiagonalTorus.gauge d) (vec a) = (a.char d : ℂ) • vec a := by
  apply ComplexAdjoint.ext
  intro i
  rw [ComplexAdjoint.root_gauge_gauge, map_smul, smul_eq_mul, root_vec]
  split
  · next h => rw [h]
  · simp only [mul_zero]

private theorem balanced_char (a : Axis) (b c : Weight)
    (h : coeff a b c ≠ 0) (d : DiagonalTorus) :
    a.char d * b.char d * c.char d = 1 := by
  apply Circle.ext
  apply mul_right_cancel₀ h
  simp only [Circle.coe_mul, Circle.coe_one, coeff, one_mul]
  refine Eq.trans ?_ (lowModeTrilinear_gauge (DiagonalTorus.gauge d) _ _ _)
  rw [vec_gauge, basis_gauge, basis_gauge]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

public theorem vanishing_of_phase (x : ℝ)
    (h : ∀ r : ℝ, Real.fourierChar (r * x) = 1) : x = 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ := turns_exp_eq_one.mp (h ((1 / 2) / x))
  rw [div_mul_cancel₀ _ hx] at hn
  have e : (1 : ℤ) = n * 2 := by
    exact_mod_cast ((div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).mp hn)
  omega

private theorem balanced_eval (a : Axis) (b c : Weight) (h : coeff a b c ≠ 0) (δ : TorusAngles) :
    a.eval δ + b.eval δ + c.eval δ = 0 := by
  apply vanishing_of_phase
  intro r
  simp only [mul_add, AddChar.map_add_eq_mul]
  simpa only [Axis.char_diag, Weight.char_diag, map_smul, smul_eq_mul] using
    balanced_char a b c h (r • δ).diag

public theorem balanced (a : Axis) (b c : Weight) (h : coeff a b c ≠ 0) (i : Fin 4) :
    a.coeff i + b.coeff i + c.coeff i = 0 := by
  have e := balanced_eval a b c h (Pi.single i 1)
  simp only [Axis.eval_apply, Weight.eval_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at e
  exact_mod_cast e

end Yamabe.TorusCap.ResonanceSupport

namespace Yamabe.TorusCap
open Yamabe.Monopole ResonanceSupport

/-- For weights nonnegative along the displacement, only zero weights contribute. -/
public theorem lowModeCubic_congr_support (δ : TorusAngles) (z z' : ComplexAdjoint) (w w' : Spinor)
    (hz : ∀ a : Axis, a.eval δ < 0 → ComplexAdjoint.root a z = 0)
    (hz' : ∀ a : Axis, a.eval δ ≤ 0 → ComplexAdjoint.root a z' = ComplexAdjoint.root a z)
    (hw : ∀ a : Weight, a.eval δ < 0 → w a = 0)
    (hw' : ∀ a : Weight, a.eval δ ≤ 0 → w' a = w a) :
    lowModeCubic z w = lowModeCubic z' w' := by
  apply congrArg Complex.re
  rw [tri_sum, tri_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  by_cases h : coeff a b c = 0
  · simp only [h, zero_mul]
  have hs := balanced_eval a b c h δ
  rcases lt_or_ge (a.eval δ) 0 with ha|ha
  · simp only [hz' a ha.le, hz a ha, mul_zero, zero_mul]
  rcases lt_or_ge (b.eval δ) 0 with hb|hb
  · simp only [hw' b hb.le, hw b hb, mul_zero, zero_mul]
  rcases lt_or_ge (c.eval δ) 0 with hc|hc
  · simp only [hw' c hc.le, hw c hc, mul_zero]
  rw [hz' a (by linarith only [hs, hb, hc]),
    hw' b (by linarith only [hs, ha, hc]), hw' c (by linarith only [hs, ha, hb])]

public theorem lowModeCubic_eq_zero_of_support (δ : TorusAngles) (z : ComplexAdjoint) (w : Spinor)
    (hz : ∀ a : Axis, a.eval δ < 0 → ComplexAdjoint.root a z = 0)
    (hw : ∀ a : Weight, a.eval δ ≤ 0 → w a = 0) :
    lowModeCubic z w = 0 := by
  rw [lowModeCubic_congr_support δ z z w 0 hz (fun _ _ => rfl)
    (fun a h => hw a h.le) (fun a h => (Spinor.zero_apply a).trans (hw a h).symm),
    lowModeCubic_zero_right]

end Yamabe.TorusCap

end

end OAI
