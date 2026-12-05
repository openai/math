module

public import OAI.Yamabe.Manifolds.Orientation.Integral
public import OAI.Yamabe.Manifolds.Orientation.Standard
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import OAI.Yamabe.Fredholm.LinearSign

namespace OAI

/-! Integration on Euclidean space. -/

public section

open MeasureTheory
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Orientation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

theorem integralForm_rn {s : Set (Rn n)} (hm : MeasurableSet s) (ω : Form (Rn n) V n) :
    (rn n).integralForm s ω = ∫ x in s, ω x (Rn.basis n) := by
  let e := (Rn.equiv n).symm.toContinuousLinearMap
  have he : Density.UnitFrame volume e :=
    ⟨(Rn.equiv n).symm.bijective, PiLp.volume_preserving_toLp (Fin n)⟩
  have col : Density.col e = Rn.basis n := by
    ext i j
    simp [Density.col, e, Pi.single_apply]
  have sign (x) : (rn n x).sgn e = 1 :=
    Fredholm.LinearOrientation.sgn_eq_one_iff.mpr (Fredholm.LinearOrientation.pos_rn n)
  simp only [integralForm_eq_integral _ he hm, sign, one_smul, col]

end Yamabe.Manifolds.Orientation

end

end OAI
