module

public import OAI.Yamabe.TorusCap.LowModes.Flag
public import OAI.Yamabe.Monopole.SpinorAct

namespace OAI

public noncomputable section

namespace Yamabe.TorusCap
open Yamabe.Monopole

namespace ComplexAdjoint

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

private def extReal (f : GaugeAlgebra →L[ℝ] E) : ComplexAdjoint →L[ℝ] E :=
  f ∘L re + Complex.I • (f ∘L im)

private theorem extReal_I (f : GaugeAlgebra →L[ℝ] E) (z : ComplexAdjoint) :
    extReal f (Complex.I • z) = Complex.I • extReal f z := by
  simp only [extReal, add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, re_rot, im_rot, map_neg]
  rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_comm]

/-- Complex-linear extension. -/
def extend (f : GaugeAlgebra →L[ℝ] E) : ComplexAdjoint →L[ℂ] E where
  toFun := extReal f
  map_add' := (extReal f).map_add
  map_smul' c z := by
    rw [RingHom.id_apply, ← Complex.re_add_im c]
    have hz (r : ℝ) (x : ComplexAdjoint) : (r : ℂ) • x = r • x := Complex.coe_smul ..
    have he (r : ℝ) (y : E) : (r : ℂ) • y = r • y := IsScalarTower.algebraMap_smul ℂ r y
    simp only [add_smul, mul_smul, hz, he, map_add, map_smul, extReal_I]
  cont := (extReal f).continuous

theorem extend_apply (f : GaugeAlgebra →L[ℝ] E) (z : ComplexAdjoint) :
    extend f z = f (re z) + Complex.I • f (im z) := by rfl

end

private def realActOne (x : GaugeAlgebra) : Spinor →L[ℂ] Spinor where
  toFun := Spinor.act x
  map_add' := (Spinor.act x).map_add
  map_smul' := Spinor.act_smul x
  cont := (Spinor.act x).continuous

private def realAct : GaugeAlgebra →L[ℝ] Spinor →L[ℂ] Spinor :=
  LinearMap.toContinuousLinearMap
    { toFun := realActOne
      map_add' x y := by
        apply ContinuousLinearMap.ext; intro v
        change Spinor.act (x+y) v = Spinor.act x v + Spinor.act y v
        rw [map_add, add_apply]
      map_smul' r x := by
        apply ContinuousLinearMap.ext; intro v
        change Spinor.act (r • x) v = r • Spinor.act x v
        rw [map_smul, smul_apply] }

/-- Complexification of the infinitesimal matter action. -/
def act : ComplexAdjoint →L[ℂ] Spinor →L[ℂ] Spinor := extend realAct

theorem act_apply (z : ComplexAdjoint) (v : Spinor) :
    act z v = Spinor.act (re z) v + Complex.I • Spinor.act (im z) v := by rfl

end ComplexAdjoint

/-- Gauge-invariant trilinear form, evaluated as
`-Spinor.omega w (ComplexAdjoint.act z v)`. -/
def lowModeTrilinear : ComplexAdjoint →L[ℂ] Spinor →L[ℂ] Spinor →L[ℂ] ℂ :=
  -(((ContinuousLinearMap.compL ℂ Spinor Spinor ℂ) ∘L Spinor.omega).flip ∘L ComplexAdjoint.act)

theorem lowModeTrilinear_apply (z : ComplexAdjoint) (w v : Spinor) :
    lowModeTrilinear z w v = -Spinor.omega w
      (Spinor.act (ComplexAdjoint.re z) v + Complex.I • Spinor.act (ComplexAdjoint.im z) v) := by rfl

@[expose] def lowModeCubic (z : ComplexAdjoint) (w : Spinor) : ℝ := (lowModeTrilinear z w w).re

theorem continuous_lowModeCubic : Continuous (Function.uncurry lowModeCubic) :=
  Complex.continuous_re.comp
    (((lowModeTrilinear.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd)

@[simp] theorem lowModeCubic_zero_left (w : Spinor) : lowModeCubic 0 w = 0 := by simp [lowModeCubic]

@[simp] theorem lowModeCubic_zero_right (z : ComplexAdjoint) : lowModeCubic z 0 = 0 := by simp [lowModeCubic]

end Yamabe.TorusCap

end

end OAI
