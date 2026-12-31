module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI
import OAI.NumberTheory.Langlands.WireSys.OrbitTag
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.RegularQuotient
import OAI.NumberTheory.Langlands.WireSys.AttainedSub

/-!
# Exact realization for attained covers

A cover extending a cover with attainment must coincide with it:
extend a regular label to either system; that label and the
invariants generate.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.IsCover

open WireSys SubRightAct ArithmeticIntersections Filter

variable {B : Base} [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    {D E : B.R.wires.SubRightAct (TimeGroup G)}

/-- Generation by invariants (here scalar cuts) and any regular label. -/
theorem generate [IsTopologicalGroup G] [CompactSpace G] (h : IsCover B D)
    {X} {m : B.R.wires.Label X G} (hm : D.fiber.RegularLabel m)
    {U : B.R.wires.Sub} (hl : U.HasLabel m) (hu : U.AttainClosed) (hs : B.D.sub ≤ U) :
    D.sub ≤ U := by
  have : D.fiber.sub.sys.Complete := h.complete
  exact hm.generate (h.continuous.comp _ (continuous_const.prodMk continuous_id))
    hl hu (h.fix.trans_le hs)

theorem exact_extension [IsTopologicalGroup G] [CompactSpace G]
    (h : IsCover B D) (hE : IsCover B E) (hc : D.sub.AttainClosed) (hle : D ≤ E) :
    D = E := by
  refine ext (le_antisymm hle.1 ?_) hle.2
  obtain ⟨_, _, _, hm⟩ := h.regular
  have hf : D.fiber ≤ E.fiber := comp_mono _ hle
  exact hE.generate (hm.extendAction hf) hm.hasLabel hc h.extends_scalar.1

theorem realize_exact [LevelCoverAPI] [CoverRealizationAPI]
    [B.Valid] [IsCompactLie G] (h : IsCover B D) [D.sub.sys.Attained] :
    ∃ n : PrimeMotion B.P G, n.IsLevel ∧ n.retained ∈ cofinite ∧ n.D = D := by
  obtain ⟨n, hn, hf, hle⟩ := CoverRealizationAPI.realize B D h
  exact ⟨n, hn, hf, (h.exact_extension (LevelCoverAPI.cover B n hn)
    D.sub.attainClosed_of_attained hle).symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.IsCover
