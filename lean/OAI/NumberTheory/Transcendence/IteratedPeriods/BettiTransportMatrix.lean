module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyFamily
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Basis

/-! # Betti transport in two frames -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyFamily

open Matrix

variable {κ : Type} {B : RationalPrincipalOpen κ} (X : CohomologyFamily B)
  {n : Type} [DecidableEq n] [Fintype n]

/-- The rational matrix of Betti path transport, viewed over ℂ. -/
def complexBettiTransport {x y : B.domain} (b : X.Mark n x) (c : X.Mark n y)
    (p : Path.Homotopic.Quotient x y) : GL n ℂ :=
  GeneralLinearGroup.map (algebraMap ℚ ℂ) (LinearEquiv.toGL b c (X.transport ℚ p))

end OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyFamily
