module

public import OAI.Yamabe.Fredholm.ManifoldOrientation
public import OAI.Yamabe.Rn.Coordinates

namespace OAI

/-! The standard orientation on `Rn n`. -/

@[expose] public section
noncomputable section
open Yamabe.Fredholm

namespace Yamabe

/-- The standard orientation on `Rn n`. -/
def Fredholm.LinearOrientation.coordinateOrientation (n : ℕ) : LinearOrientation (Rn n) :=
  LinearOrientation.cmap (Rn.equiv n).symm.toContinuousLinearMap (LinearOrientation.standard n)

lemma Fredholm.LinearOrientation.pos_rn (n : ℕ) : LinearOrientation.Pos
    (LinearOrientation.standard n) (LinearOrientation.coordinateOrientation n)
    (Rn.equiv n).symm.toContinuousLinearMap :=
  ⟨(Rn.equiv n).symm.bijective, rfl⟩

namespace Manifolds

/-- The standard orientation on `Rn n`. -/
def Orientation.rn (n : ℕ) : Orientation (Rn n) :=
  Orientation.const (LinearOrientation.coordinateOrientation n)

end Manifolds
end Yamabe

end

end

end OAI
