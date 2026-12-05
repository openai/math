module
public import OAI.Yamabe.Monopole.TorusMatter

namespace OAI

/-! Spinor basis vectors are weight vectors. -/

namespace Yamabe.TorusCap.ResonanceSupport
open Yamabe.Monopole

public theorem basis_gauge (d : DiagonalTorus) (b : Weight) :
    Spinor.gauge (DiagonalTorus.gauge d) (Spinor.basis b) = (b.char d : ℂ) • Spinor.basis b := by
  apply Spinor.ext
  intro j
  rw [Spinor.gauge_gauge, Spinor.smul_apply, Spinor.basis_apply]
  split
  · next h => rw [h]
  · simp only [mul_zero]

end Yamabe.TorusCap.ResonanceSupport

end OAI
