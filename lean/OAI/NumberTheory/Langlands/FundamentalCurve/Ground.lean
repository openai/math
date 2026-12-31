module

public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-!
# Ground data for graph tests

Minimal package: the pose group, the space of compact-place points, and the
measure used for local contact tests (Definition `fc:gates:test`).
We put no conditions on the measures here; when connecting to the actual
arithmetic we will use `λ_χ` on the punctured group, extended by zero at 1.
-/

@[expose] public section

open MeasureTheory TopologicalSpace

namespace OAI.NumberTheory.Langlands.FundamentalCurve

/-- Data used to define contact tests for graphs. -/
structure Ground where
  /-- Compact factor of the group of motions. -/
  K : Type
  [group : Group K]
  [top : TopologicalSpace K]
  [meas : MeasurableSpace K]
  [isTop : IsTopologicalGroup K]
  [borel : BorelSpace K]
  [compact : CompactSpace K]
  [t2 : T2Space K]
  [second : SecondCountableTopology K]
  /-- Points on the compact-place orbits only; disjoint union topology. -/
  Pt : Type
  [ptTop : TopologicalSpace Pt]
  [act : MulAction (TimeGroup K) Pt]
  /-- Local contact measure. -/
  contact : Pt → Measure (TimeGroup K)

namespace Ground

attribute [instance] group top meas isTop borel compact t2 second ptTop act

/-- Poses (the split motion group). -/
abbrev Z (G : Ground) := TimeGroup G.K

end Ground
end OAI.NumberTheory.Langlands.FundamentalCurve
