module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemperatureComparison

/-!
# Pairing a furnace with a cold model at the same parameters
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open OAI.NumberTheory.Transcendence.Schanuel Tensor Tensor.Flat Filter

variable {ι : Type}

/-- Pairing: recover deterministic cold volumes at the same
parameters and have pointwise upper condition (rational inputs
suffice). We also require the coefficient field for the furnace
to contain algebraic numbers, for convenience of Fourier gates. -/
structure Pairing (C : PriceSystem ι) (b : ColdModel C.mood) (v : Profile) : Prop
    extends b.RealizesProfile v where
  side : b.side = C.side
  skirt : ∀ᶠ i in C.U, Skirt v ⊥ (.id _) (C.wheel i)
  armed : C.fire.Armed

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
