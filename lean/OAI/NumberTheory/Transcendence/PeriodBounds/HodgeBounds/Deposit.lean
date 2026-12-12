module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArchChart
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ProfileBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.GridFields

/-!
# Deposits, the Hodge assignment candidate for ProfileBounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Arena LimitStates

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
  {I : Type} [Fintype I] [DecidableEq I]
  {b : MarkedBlock P I}

namespace ArchChart

variable [Digit] {α : Type} {B : Batch α} {t : Therm}
    (E : ArchChart b) (W : Square B t)

/-- Assignment (D-scale), using grid nodes of weight zero. -/
def cp (j : α) (x : P.Y) : ComplexState (B.arena j) t I :=
  Vec.assign (E.B x) (Vec.line W j 0) (E.F x)

/-- The common-band restrictions. -/
def deposit : Bank B P I :=
  fun j K x => (E.cp W j x).restrict (K.all _)

end ArchChart
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
