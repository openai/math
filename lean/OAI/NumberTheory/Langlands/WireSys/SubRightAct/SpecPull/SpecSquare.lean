module

public import OAI.NumberTheory.Langlands.PointPersistence

/-! Naturality of ambient-extension pull along horizontal restriction. -/

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct.SpecPull

open ArithmeticIntersections Arith FundamentalCurve

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]
  {G H G' H' : Type} [Group G] [Group H] [Group G'] [Group H']
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace G'] [TopologicalSpace H']
  {D : R.wires.SubRightAct G} {E : S.wires.SubRightAct H}
  {D' : R.wires.SubRightAct G'} {E' : S.wires.SubRightAct H'}
  {m : Map R S} {h : m.Strong} {f : G →* H} {f' : G' →* H'}
  [HaveRestricts]
  (s : D.SpecPull E h f) (sep : E.Separated) (k : E'.sub ≤ E.sub)

include s sep k

public theorem square (s' : D'.SpecPull E' h f') (j : D'.sub ≤ D.sub) (x : E.Spec) :
    D'.pullSpec E' m (E'.sub.restrictSpec E.sub x) =
    D'.sub.restrictSpec D.sub (D.pullSpec E m x) := by
  have e (x) : E'.sub.restrictSpec E.sub (E.restrictSpec x) = E'.restrictSpec x :=
    HaveRestricts.realize k x
  rw [← sep.restrict_lift x, e, s.ambient, s'.ambient]
  exact (HaveRestricts.realize j _).symm

public theorem project_eq (s' : D'.Persistent E' h f')
    {q : G →* G'} (j : D.QuotientPoints D' q)
    {x y : E.Spec} (nx : ¬ (D.pullSpec E m x).IsGeneric)
    (e : D.pullSpec E m x = D.pullSpec E m y) :
    E'.sub.restrictSpec E.sub x = E'.sub.restrictSpec E.sub y := by
  have a := s.square sep k s'.toSpecPull j.le
  apply s'.unique
  · rwa [a, j.isGeneric_iff]
  · rw [a,a,e]

end OAI.NumberTheory.Langlands.WireSys.SubRightAct.SpecPull
