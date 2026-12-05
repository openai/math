module

public import OAI.Yamabe.TorusCap.DiskBundle.Coframe
public import OAI.Yamabe.Monopole.RotationGroup
public import OAI.Yamabe.Monopole.QuaternionBasic

namespace OAI

set_option autoImplicit false
@[expose] public noncomputable section
namespace Yamabe.TorusCap
open Monopole
open scoped Real

/-- Infinitesimal generator of CCW 01-rotations, in the two Spin factors. -/
def gen01 : ImaginaryQuaternion × ImaginaryQuaternion :=
    ((-1/2 : ℝ) • ImaginaryQuaternion.Z, (1/2 : ℝ) • ImaginaryQuaternion.Z)

def rot01SO (u : UnitAddCircle) : SO4 := Function.invFun SO4.mat (rot01 u)
def rot12SO (u : UnitAddCircle) : SO4 := Function.invFun SO4.mat (rot12 u)

namespace DiskBundle

def rot (p : Slope) : SO4 := rot12SO (delta p)

/-- Transition from cylinder frame to cap frame. Argument: marked y coordinate. -/
def shift (p : Slope) (y : UnitAddCircle) : SO4 := rot01SO y * rot p

/-- Angular differential in ambient disk bundle coordinates. -/
def darg (w : ℂ × CoreTorus) : Vec →L[ℝ] ℝ :=
  (2 * π)⁻¹ • (Complex.imCLM ∘L (w.1⁻¹ • ContinuousLinearMap.fst ℝ ℂ (ℝ × ℝ)))

lemma darg_apply (w v) : darg w v = (v.1 / w.1).im / (2 * π) := by
  simp [darg, div_eq_inv_mul]

variable (p : Slope)

/-- Scalar connection form: (2π−F')dφ − F'da/2. -/
def omega01 (w : ℂ × CoreTorus) : Vec →L[ℝ] ℝ :=
  let t := deriv (profile p) (radius w)
  (2 * π - t) • darg w - (t / 2) •
    (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℂ (ℝ × ℝ))

lemma omega01_apply (w v) :
    omega01 p w v = (2 * π - deriv (profile p) (radius w)) * darg w v
      - deriv (profile p) (radius w) / 2 * v.2.1 := rfl

def alpha (w : DiskBundle) : Vec →L[ℝ] (ImaginaryQuaternion × ImaginaryQuaternion) :=
    (omega01 p (val w)).smulRight gen01

lemma alpha_apply (w v) : alpha p w v = omega01 p (val w) v • gen01 := rfl

end DiskBundle
end Yamabe.TorusCap

end

end OAI
