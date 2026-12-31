module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.AbTime
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic

/-! Straightness (final clause of P6 fun:straight). -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

open ArithmeticIntersections

variable {B : Base} (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B)

def AllStraight : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G] (m : PrimeMotion B.P G), m.IsLevel → T.Straight m

theorem allStraight [T.Valid] [HasPicard T.K] (h : AbTime T.K) : AllStraight T :=
  fun _ hm ↦ T.straight_of_finite_centers (fun q ↦ h.finite_center q.proj q.proj_surjective) hm

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun
