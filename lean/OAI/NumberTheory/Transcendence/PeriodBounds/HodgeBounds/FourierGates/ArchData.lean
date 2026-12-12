module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Assumptions

/-!
# Bundled arch furnace

Convenience for FourierGates syntax. Register arguments typically kept untagged
in formulas here (in particular they can be prescribed before a pod
is chosen).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation

/-- Data for the archimedean kiln, including the prices. -/
structure Pod (ι : Type) where
  b : ChargeScale ι
  s : ι → Side
  p : ∀ i, ThermalPrice.Thermal (b.t i)

namespace Pod

variable {ι : Type} (F : Pod ι)

abbrev C := PriceSystem.arch F.b F.s F.p
abbrev W := F.b.env F.s F.p

abbrev safe (X : Reg ι) := X.safe F.b.arch
abbrev post (X : Reg ι) := X.post F.W

variable [Hot]
abbrev H (X : Reg ι) := Hall F.C (F.safe X)
abbrev E (X : Reg ι) := Cell F.W (F.post X)

end Pod

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
