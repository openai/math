module

public import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Liftable
public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.ShearTest
public import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Operations
public import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Action

/-!
# Pad interface port for macro use

Assume `[StateSpace.Facts] [Microstates.Port]` (and typically `[DigitScale.Facts]`
for other macro properties). Here we also add basic sources for
liftability: the marker, and a test criterion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth

namespace Microstates
/-- Sources of liftability. -/
class Seed : Prop where
  any_maxwell [StateSpace.Facts] [Ready] (d : Microstates) (α : Type) [Finite α] :
    ∃ x : d.Pad α, Maxwell x
  tested [StateSpace.Facts] [Ready] {ι : Type} {M : DigitScale ι} {x : FullRegister M Unit}
      (hb : LimitState.Band 0 1 x) (a : StateFamily M.toScaledFamily fun i => Line (M.N i))
      (ha : StateFamily.Caps 0 1 a) (hs : StateFamily.sq x.rep (M.addHot a) = 0)
      (hu : M.Tested a) : FullRegister.Liftable x
  mark [StateSpace.Facts] [Ready] {ι : Type} (M : DigitScale ι) (α : Type) [Finite α] :
    FullRegister.Liftable (FullRegister.marker M α)

/-- Aggregate. -/
class Port : Prop extends Ready, GLAction, RepDistance, Paired, Seed

theorem Port.of_estimates [Ready] [GLAction] [RepDistance] [Paired] [Seed] : Port := {}

theorem exists_maxwell_any [StateSpace.Facts] [Ready] [Seed] (d : Microstates) (α : Type) [Finite α] :
    ∃ x : d.Pad α, Maxwell x :=
  Seed.any_maxwell d α

end Microstates

namespace FullRegister

variable [StateSpace.Facts] [Microstates.Ready] [Microstates.Seed] {ι : Type}

/-- For scalar plates: a finite shear test at half width suffices.
See `DigitScale.Tested`; no length control on the extension is required. -/
theorem liftable_of_low {M : DigitScale ι} {x : FullRegister M Unit} (hb : LimitState.Band 0 1 x)
    (a : StateFamily M.toScaledFamily fun i => Line (M.N i)) (ha : StateFamily.Caps 0 1 a)
    (hs : StateFamily.sq x.rep (M.addHot a) = 0)
    (hu : M.Tested a) : Liftable x :=
  Microstates.Seed.tested hb a ha hs hu

theorem liftable_marker (M : DigitScale ι) (α : Type) [Finite α] :
    Liftable (marker M α) :=
  Microstates.Seed.mark M α

end FullRegister

end OAI.NumberTheory.Transcendence.Schanuel
