module

public import OAI.Yamabe.TorusCap.DiskBundle.Coframe
public import OAI.Yamabe.Monopole.RotationGroup
public import OAI.Yamabe.Monopole.QuaternionBasic

/-!
The rotation between the collar and global frames determines the Levi-Civita connection
in the global coframe.
-/

namespace OAI

@[expose] public noncomputable section
namespace Yamabe.TorusCap
open Monopole
open scoped Real

/-- Infinitesimal generator of CCW 01-rotations (per radian), in the two Spin factors. -/
def gen01 : ImaginaryQuaternion × ImaginaryQuaternion :=
    ((-1 / 2 : ℝ) • ImaginaryQuaternion.Z, (1 / 2 : ℝ) • ImaginaryQuaternion.Z)

def rot01SO (u : UnitAddCircle) : SO4 := Function.invFun SO4.mat (rot01 u)

namespace DiskBundle

/-- First rotate in the 12-plane, then in the 13-plane. -/
def MeridianAlignment.rotate (p : Slope) (x : E4) : E4 :=
  let t := MeridianAlignment.cos12 p * x 1 + MeridianAlignment.sin12 p * x 2
  E4.mk (x 0) (MeridianAlignment.cos13 p * t + MeridianAlignment.sin13 p * x 3)
    (-MeridianAlignment.sin12 p * x 1 + MeridianAlignment.cos12 p * x 2)
    (-MeridianAlignment.sin13 p * t + MeridianAlignment.cos13 p * x 3)

/-- Rotation from cylinder coframe to polar coframe. -/
def rot : Slope → SO4
  | .old => 1
  | .new k => Classical.epsilon (fun g => ∀ x, SO4.val g x = MeridianAlignment.rotate (.new k) x)

/-- Transition from cylinder coframe to cap coframe. Argument: marked y coordinate. -/
def shift (p : Slope) (y : UnitAddCircle) : SO4 := rot01SO y * rot p

/-- Angular differential (in turns) in ambient DiskBundle coordinates, set to zero on core. -/
def darg (w : ℂ × CoreTorus) : Vec →L[ℝ] ℝ :=
  (2 * π)⁻¹ • (Complex.imCLM ∘L (w.1⁻¹ • ContinuousLinearMap.fst ℝ ℂ (ℝ × ℝ)))

lemma darg_apply (w v) : darg w v = (v.1 / w.1).im / (2 * π) := by
  simp [darg, div_eq_inv_mul]

variable (p : Slope)

/-- Scalar connection form: (2π−T)dφ − T tw(da,db), T = profileSlope. -/
def omega01 (w : ℂ × CoreTorus) : Vec →L[ℝ] ℝ :=
  let t := profileSlope p (radius w)
  (2 * π - t) • darg w -
    t • (cigarTwist p ∘L ContinuousLinearMap.snd ℝ ℂ (ℝ × ℝ))

lemma omega01_apply (w v) :
    omega01 p w v = (2 * π - profileSlope p (radius w)) * darg w v
      - profileSlope p (radius w) * cigarTwist p v.2 := rfl

def alpha (w : DiskBundle) : Vec →L[ℝ] (ImaginaryQuaternion × ImaginaryQuaternion) :=
    (omega01 p (val w)).smulRight gen01

lemma alpha_apply (w v) : alpha p w v = omega01 p (val w) v • gen01 := rfl

end DiskBundle
end Yamabe.TorusCap

end

end OAI
