module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowScores
public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-! # Wires and generic arrows -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

variable {G : Ground}

/-- Wires: neutral objects and *all* ambient generic arrows between them,
with scores. Zero is allowed (not as tensor position). -/
structure Wires (A : Arena G) (k : Type) [Field k] where
  C : Ac.{0}
  [tensor : Tensor C]
  scalar : k → (X : C) → Mor X X
  score : {X Y : C} → Scores A (Mor X Y)

attribute [instance] Wires.tensor

namespace Wires

variable {A : Arena G} {k : Type} [Field k] (W : Wires A k)
variable {X Y : W.C}

-- Shorthands. Prefer `W.score.rank` etc for consistent head constants in rewriting.
abbrev rat := (W.score (X := X) (Y := Y)).rat
abbrev rank := (W.score (X := X) (Y := Y)).rank
abbrev height := (W.score (X := X) (Y := Y)).height
abbrev tr := (W.score (X := X) (Y := Y)).tr
abbrev depth := (W.score (X := X) (Y := Y)).depth
abbrev q := (W.score (X := X) (Y := Y)).q
abbrev tan := (W.score (X := X) (Y := Y)).tan
abbrev Clear := (W.score (X := X) (Y := Y)).Clear
abbrev StrictAt := (W.score (X := X) (Y := Y)).StrictAt
abbrev Strict := (W.score (X := X) (Y := Y)).Strict

/-- Rank of a wire. -/
@[implicit_reducible] def size (X : W.C) : ℝ := W.score.rank (aid X)

/-- Wires in the pool (nonzero). -/
abbrev Live := {X : W.C // 0 < W.size X}
