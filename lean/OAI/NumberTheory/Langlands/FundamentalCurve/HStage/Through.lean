module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Jet
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointDefs

/-!
# Grade readings

Given a point on the target stage, get a probe on the source stage,
with weight equal to the mass increment.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HStage

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} (S T : HStage R W)
variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G) (s : Sample P G)
  (x : Point T.H) (a b : Profile G)

/-- Reading through a grade (`T := S` typically).

Normalized by dividing by `t.mult`, **not** dividing by mass.
Uses a fixed broad width; should agree with the reading at any width in scope.
-/
def through (X : S.H.C) : ℝ :=
  x ((S.jet T l s (b.mass + 1) a b).c X) / t.mult

@[fun_prop] theorem continuous_through (X : S.H.C) :
    Continuous (fun x => S.through T l s x a b X) :=
  (Point.continuous_apply _).div_const _

end OAI.NumberTheory.Langlands.FundamentalCurve.HStage
