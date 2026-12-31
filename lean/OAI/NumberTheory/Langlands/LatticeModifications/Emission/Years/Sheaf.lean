module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grove.Fits.SeedSize

/-! Bare window -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {T : Theme I}

def sheaf (x : Years K T) (U : UFrame I) (F : Face) (m : T.Records) (n : ℕ) :
    (x.scene U F m).seed.Obj → Prop :=
  ((x.stage U).bill F m).grove.Fits F n

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
