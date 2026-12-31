module

public import OAI.NumberTheory.Langlands.Cover
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.CompactBasic
public import OAI.NumberTheory.Langlands.CocycleBasic
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.MeasureTheory.Langlands.LocallyCompactPolish
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.FundamentalCurve.IsCover.CoverExact
import OAI.NumberTheory.Langlands.WireSys.RegularOrbitExt
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.CocycleEmb

/-!
# Cocycle representing a cover

Each cover gives a scalar cocycle (edge of the regular label), such that
splitting in any attained subsystem containing scalar cuts is equivalent
to that subsystem containing all the cuts of the cover.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.IsCover

open MeasureTheory.Langlands

open ArithmeticIntersections WireSys
open scoped Ac

variable {B : Base} [B.Valid] [B.R.NeutralTensor]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G]
  {D : B.R.wires.SubRightAct (TimeGroup G)}

attribute [local instance 90] polishSpace_of_lc

theorem exists_cocycle [B.D.sub.sys.Complete] (h : IsCover B D) :
    ∃ (X : B.R.N) (p : B.D.sub.sys.Label (X ⊗ₒ X) G),
      B.D.sub.sys.IsCocycle X p ∧ ∀ {V : B.R.wires.Sub} [V.sys.Attained]
        (i : B.D.sub ≤ V), V.sys.CanSplit X ((Sub.inclusion i).label p) ↔ D.sub ≤ V := by
  have : D.fiber.sub.sys.Complete := h.complete
  obtain ⟨X,m,_,hm⟩ := h.regular
  have he : B.D.sub.HasLabel m.edge := h.fix ▸ hm.edge_fixed
  obtain ⟨p,hp⟩ := he.exists_lift
  refine ⟨X, p, ?_, ?_⟩
  · rw [← B.D.sub.incl.label_isCocycle, hp]
    exact m.isCocycle_edge hm.pos
  · intro V _ i
    have hs : B.R.wires.Splits X (V.incl.label ((Sub.inclusion i).label p)) m := by
      rw [← Emb.comp_label]
      exact hp
    rw [Sub.canSplit_iff_of_splits hs hm.pos]
    exact ⟨fun hh => h.generate hm hh (V.attainClosed_of_attained) i, hm.hasLabel.mono⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.IsCover
