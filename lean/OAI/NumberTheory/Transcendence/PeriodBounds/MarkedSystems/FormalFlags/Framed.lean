module

public import OAI.NumberTheory.Transcendence.Groups.VecSpan
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.ModuleFlag

/-!
# Flags from frames

We use these formulas over rings too. Degree convention, coordinate steps
and description by a matrix: adapted from `PeriodBounds.FlagInterpolation.DigitBand`
(`FlagInterpolation.std`, `FlagInterpolation.Shows`); here over any commutative ring.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

variable {R : Type} [CommRing R] {n : Type} [Fintype n]

/-- Submodule from the indicated columns of M. -/
def pick (M : Matrix n n R) (I : Set n) : Submodule R (n → R) :=
  (Submodule.pi Iᶜ ⊥).map M.mulVecLin

/-- For invertible M: flag given by its columns at the indicated levels. -/
def framed (M : Matrix n n R) (d : n → ℤ) : ModuleFlag R n :=
  fun i => (Submodule.pi {j | d j < i} ⊥).map M.mulVecLin

/-- Extend a coordinate flag along a field homomorphism. -/
def ModuleFlag.vecScale {K L : Type} [Field K] [Field L] (σ : K →+* L) (F : ModuleFlag K n) : ModuleFlag L n :=
  fun i => Groups.vecSpan σ (F i)

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
