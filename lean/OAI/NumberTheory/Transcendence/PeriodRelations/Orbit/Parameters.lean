module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Adic
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.PolynomialBound

/-!
# Orbit bound (internal PT interface)
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Orbit

open Marked Polytime

/-- Parameters for `Bound` in polynomial time. Not computing certificates. -/
class BoundPT : Prop where
  params : CanPT
    (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] (Y : MumfordTate.Sys K n),
      Basic Y ⟶ₚ
        SOMEP X C, Ensure (Bound (adicHom Y) X C) (Get X ∧ₚ Static C))

end OAI.NumberTheory.Transcendence.PeriodRelations.Orbit
