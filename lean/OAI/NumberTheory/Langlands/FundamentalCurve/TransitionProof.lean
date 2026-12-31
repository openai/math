module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ComparisonInput
public import OAI.NumberTheory.Langlands.LevelRegular
import OAI.NumberTheory.Langlands.FundamentalCurve.IsCover.CoverExact
import OAI.NumberTheory.Langlands.CoverQuotient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Dense
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.SubFixAttained
import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Quotient and transition theorem

Rather than separately checking qualification for retimed systems, we
send the cover through any skew quotient and realize. This yields a
level with exactly the expected action (attainment). Its motion matches
by tangent recovery.

If given any other level already receiving transition with this skew
hom, the levels agree outside sparse set, hence have identical systems.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections TimeGroup Filter Function

variable [ActionPitchAPI] [LevelCoverAPI] [LevelRegularAPI]
    [LevelAttainmentAPI] [CoverRealizationAPI]

section

variable {B : Base} [B.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    [BorelSpace H] [IsCompactLie H]
    {m : PrimeMotion B.P G} {n : PrimeMotion B.P H}
    {f : TimeGroup G →ₜ* TimeGroup H}

omit [LevelCoverAPI] [LevelRegularAPI] [LevelAttainmentAPI] [CoverRealizationAPI] in
private theorem of_action (hm : m.IsLevel) (hn : n.IsLevel) (hf : TimePreserving f)
    (ha : n.D.comp f.toMonoidHom ≤ m.D) : m.Transition n f := by
  refine ⟨hf, ?_⟩
  filter_upwards [hm.retained_mem, hn.retained_mem] with p hp hp'
  exact ActionPitchAPI.pitch _ _ _ _ hm hn hf ha hp hp'

private theorem realize_action (hm : m.IsLevel)
    (hf : TimePreserving f) (hs : Surjective f) :
    ∃ n : PrimeMotion B.P H, n.IsLevel ∧ m.Transition n f ∧
      n.retained ∈ cofinite ∧ m.D.QuotientAction n.D f.toMonoidHom := by
  let D := m.D.desc f.toMonoidHom hs
  have hq : m.D.QuotientAction D f.toMonoidHom := m.D.quotientAction_desc _ _
  have hc := hm.cover.quotient_regular hm.regular hf hq
  have := hm.attained
  have : D.sub.sys.Attained := m.D.attained_fix _
  obtain ⟨n, hn, hn', he⟩ := hc.realize_exact
  rw [← he] at hq
  exact ⟨n, hn, of_action hm hn hf hq.comp_le, hn', hq⟩

private theorem quotient_of_transition [SameLevelAPI] (hm : m.IsLevel) (hn : n.IsLevel)
    (h : m.Transition n f) : m.D.QuotientAction n.D f.toMonoidHom := by
  obtain ⟨n', hn', h', _, hq⟩ := realize_action hm h.toTimePreserving
    (hn.transition_surjective h)
  have same : n.Transition n' (.id _) := by
    refine ⟨.id, ?_⟩
    filter_upwards [h.event, h'.event] with p hp hp' e
    exact (hp e).symm.trans (hp' e)
  rwa [SameLevelAPI.same B n n' hn hn' same]

end

public theorem skewQuotient_of_pitch : SkewQuotientAPI where
  quotient := by
    intro B _ G _ _ _ _ _ H _ _ _ _ _ m f hm hf hs
    obtain ⟨n, hn, h, h', _⟩ := realize_action hm hf hs
    exact ⟨n, hn, h, h'⟩

public theorem transition_of_pitch [SameLevelAPI] : TransitionAPI where
  comparison := by
    intro B _ _ G _ _ _ _ _ H _ _ _ _ _ m n hm hn
    exact {
      quotient h := quotient_of_transition hm hn h
      alpha_eq h := ActionPitchAPI.pitch _ _ _ _ hm hn h.toTimePreserving
        (quotient_of_transition hm hn h).comp_le
      transition := of_action hm hn
    }

end OAI.NumberTheory.Langlands.FundamentalCurve
