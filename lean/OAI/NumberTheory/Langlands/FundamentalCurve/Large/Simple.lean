module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Large.Net
public import OAI.NumberTheory.Langlands.FundamentalCurve.Large.BigTorsor
public import Mathlib.Topology.Separation.CompletelyRegular
import OAI.NumberTheory.Langlands.FundamentalCurve.Large.BigTorsor.Reduce
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CompactCor
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoeffClassification

/-!
# Large coefficients on simply connected covers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Large

open Sites CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}
variable {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Constancy, as in `SimpleSite.constant_regular`, now for large target spaces.
Includes metrizable spaces. -/
theorem constant (h : SimpleSite D)
    {M : Type 1} [TopologicalSpace M] [T2Space M] [CompletelyRegularSpace M]
    (s : (X : D.Test) → C(X.base.space, M))
    (nat : ∀ {X Y : D.Test} (f : X ⟶ Y) x, s Y (locMap f x) = s X x) :
    ∃! m, ∀ X x, s X x = m := by
  obtain ⟨X, ⟨x⟩⟩ := h.hasTest
  refine ⟨s X x, ?_, fun m e => (e X x).symm⟩
  intro Y y
  by_contra ne
  obtain ⟨f, c, a, b⟩ := CompletelyRegularSpace.completely_regular _ _ isClosed_singleton ne
  obtain ⟨m, e, -⟩ := h.constant (fun X => ⟨f ∘ s X, c.comp (s X).continuous⟩)
    (fun g x => congrArg f (nat ..))
  exact zero_ne_one (a.symm.trans ((e Y y).trans ((e X x).symm.trans (b rfl))))

variable [IsSite D]

/-- Every [G]-torsor on a simple site with net is trivial, for G any metrizable
topological group of the topos universe. -/
theorem trivial_metric (net : HasNet D) (h : SimpleSite D)
    [MetrizableSpace G] (P : BigTorsor D G) : P.HasSection := by
  obtain ⟨r⟩ := P.reduce net
  obtain ⟨s, hs⟩ := h.section_exists r.Q
  exact ⟨fun X => r.embed (s X), fun f => by rw [r.natural, hs]⟩

/-- Same for compact Hausdorff groups. -/
theorem trivial_compact (net : HasNet D) (h : SimpleSite D)
    [T2Space G] [CompactSpace G] (P : BigTorsor D G) : P.HasSection := by
  obtain ⟨r⟩ := P.reduce net
  obtain ⟨s, hs⟩ := h.section_compact r.Q
  exact ⟨fun X => r.embed (s X), fun f => by rw [r.natural, hs]⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Large
