module

public import OAI.Yamabe.TorusCap.Hexagonal.Basic
public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Manifolds.ThreeTorus

namespace OAI

set_option autoImplicit false
@[expose] public noncomputable section
namespace Yamabe.TorusCap.Hexagonal
open Manifolds

def frameL : (ℝ × (Fin 3 → ℝ)) ≃L[ℝ] E4 :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr hex).trans <|
    (Fin.consLinearEquiv ℝ (fun _ : Fin 4 => ℝ)).toContinuousLinearEquiv.trans
      E4.equiv.symm

lemma frameL_apply (v) : frameL v = E4.ofFun (Fin.cons v.1 (hex v.2)) := rfl

lemma frameL_symm_apply (w) :
    frameL.symm w = (w 0, hex.symm (fun i => w i.succ)) := rfl

lemma frameL_col (i) : frameL (col i) = E4.basis i := by
  ext j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [frameL_apply, col_zero, col_succ, hex_e, Pi.single_apply]
  exact (Fin.succ_ne_zero _).symm

/-- Constant collar coframe. -/
def frame (_ : ℝ × Tor3) : (ℝ × (Fin 3 → ℝ)) →L[ℝ] E4 := frameL

lemma frame_apply (v w) : frame v w = frameL w := rfl

lemma frame_inverse (v) : (frame v).inverse = frameL.symm := by simp [frame]

end Yamabe.TorusCap.Hexagonal

end

end OAI
