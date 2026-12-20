module

public import OAI.NumberTheory.ShaAV.NN.Basic
public import OAI.NumberTheory.ShaAV.Smooth.Arc

/-! ## Series of forms used for packet marking -/

@[expose] public section
noncomputable section

namespace SAV.Mark

/-- Taylor series of a form in the translated parameter chart and
the frame given by the `i`th coordinate. -/
def jet [NNData] (X : AV) (z : X) (i : X.ι) (L : ℕ) (f : X → ℂ) :
    MvPowerSeries (Fin X.g) ℂ :=
  (X.param.arc 0).eval (fun y => f (z + y) / X.coord (z + y) i ^ L)

end SAV.Mark
