module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.HasKit.Kit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Exists
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.OptimizerLaws

/-!
# Factory contract

Central variation lemma: given geometric kit for sample whose phase
is π, construct full variation stage at this phase. This file is
the interface (a proposition).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open ArithmeticIntersections

class StageFactory : Prop where
  exists_stage [Serre.Available.{0}] {R : Arith} [R.Ambient]
    {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
    [IsTopologicalGroup G] [CompactSpace G]
    (M : ModeAlg) {P : PrimePlaces R} {s : Sample P G} {π : TimeGroup G → M.Mat} :
    s.OptimizerLaws → Continuous π → (∀ z, π z * star (π z) = 1) →
    HasKit M s.D π → HasStage M s.D π

end OAI.NumberTheory.Langlands.FundamentalCurve.Var

