module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ComparisonInput
public import OAI.NumberTheory.Langlands.LevelActionAPI
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActQuotient
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleTransition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.FamilyQuotient.SampleProjectionAction

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Function TimeGroup

variable [SingleLevelActionAPI]
    {B : Base} [B.Valid] [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    [BorelSpace H] [IsCompactLie H]
    {m : PrimeMotion B.P G} {n : PrimeMotion B.P H}

theorem quotient_straight (hm : m.IsLevel) (hn : n.IsLevel)
    (q : G →ₜ* H) (hq : Surjective q) (h : m.Transition n (map q)) :
    m.D.QuotientAction n.D (map q).toMonoidHom :=
  (h.projects hq hm.retained_mem hn.retained_mem).quotient.quotient hm.sampleAction hn.sampleAction

theorem sameLevel_of_action : SameLevelAPI where
  same := by
    intro B _ _ G _ _ _ _ _ m n hm hn h
    exact (quotient_straight hm hn (.id _) surjective_id h).eq_comp_of_injective injective_id

end OAI.NumberTheory.Langlands.FundamentalCurve
