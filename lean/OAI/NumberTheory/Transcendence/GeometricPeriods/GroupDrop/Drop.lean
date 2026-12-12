module

public import OAI.NumberTheory.Transcendence.GeometricPeriods.PeriodLift.Delta.Spec


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.GeometricPeriods.GroupDrop

open PeriodBounds.MarkedSystems PeriodLift
open Filter Matrix

variable {W : Hall} {n : Type} [DecidableEq n] [Fintype n]

/-- Drop on the approximants. The fine sheets miss x;
and groups can't stabilize even on a subsequence.

Also drop already for algebraic points: can take one on the fine sheet. -/
structure Drop (X : Folio W n) (D : Track W) : Prop where
  drops : ∀ᶠ t in atTop, D.H X t < X.mt
  misses : ∀ᶠ t in atTop, W.a ∉ W.loc '' D.S t
  varies (H : Subgroup (GL n ℂ)) : ∀ᶠ t in atTop, D.H X t ≠ H
  generic (t : ℕ) : ∃ z : (D.Z t).Mark, (D.pass t).lift z ∈ D.S t ∧ Generic z
  points : ∀ᶠ t in atTop,
    ∃ (J : Hall) (g : Course J W), g.here.lift J.zero ∈ D.S t ∧
      Function.Surjective g.ψ ∧ Function.Surjective (algebraMap J.E J.A) ∧
      Generic J.zero ∧ (X.pull g).mt < X.mt

end OAI.NumberTheory.Transcendence.GeometricPeriods.GroupDrop
