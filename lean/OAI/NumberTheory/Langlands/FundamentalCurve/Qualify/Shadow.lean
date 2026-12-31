module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.QualifyTurn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI

/-!
# Core reflection property
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac

variable {B : Base} [B.R.NeutralTensor]

/-- Wire horizontal systems present core cuts faithfully. -/
structure Reads {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (M : PrimeMotion B.P G) : Prop where
  valid : M.sample.Valid 1
  action : M.sample.Action
  core {A : B.R.N} {Y} : Member M.D A Y ↔ M.sample.Core (B.R.ofN A) Y
  turn {A : B.R.N} {Y} (z) :
    Member M.D A Y → turn M.D A z Y = M.sample.act (B.R.ofN A) z Y

structure ReadsAll (B : Base) [B.R.NeutralTensor] : Prop where
  scalar : Reads B.P.scalarMotion
  reads {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] (M : PrimeMotion B.P G) :
    M.Valid → M.Horizon → Reads M

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
