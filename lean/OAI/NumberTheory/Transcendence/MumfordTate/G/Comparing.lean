module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateSys
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConcreteDefs

/-! # Comparison on a given p-adic comparison rule -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

open Deep MumfordTate

namespace Deep.PP

/-- Geometric prerequisites. -/
class RealGeometry (pp : PP) : Prop where
  geo : G.RealGeo (Geometric pp) tateSys

lemma realGeo (pp : PP) [RealGeometry pp] : G.RealGeo (Geometric pp) tateSys :=
  RealGeometry.geo

/-- Comparison on geometric systems at number fields. -/
class Comparing (pp : PP) : Prop where
  comparison : ComparisonAll (Geometric pp)

lemma comparison (pp : PP) [Comparing pp] : ComparisonAll (Geometric pp) :=
  Comparing.comparison

end Deep.PP

namespace MumfordTate

variable {pp : PP} {K : IntermediateField ℚ ℂ} [NumberField K]
variable {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}

theorem Geometric.comparison [pp.Comparing] (hx : Geometric pp K X) :
    X.Comparison := pp.comparison X hx

theorem GeometricAt.comparison [pp.Comparing] (hx : GeometricAt pp K X) :
    X.Comparison := pp.comparison X hx

end MumfordTate
end OAI.NumberTheory.Transcendence
