module

public import OAI.Yamabe.Manifolds.Bundle.VectorSections
public import OAI.Yamabe.Manifolds.ConvexGluing

namespace OAI

/-!
Sections satisfying convex pointwise constraints.
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds.Bundle

open Set Filter Topology

variable {X E : Type*} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : VectorBundle X E} {n : ℕ∞} [HasSmoothBumps n X] {s : Set X} {c : X → Set E}

lemma RegularOn.exists_smoothSectionOn_mem_convex [LindelofSpace s] (hP : P.RegularOn n s)
    (hc : ∀ x ∈ s, Convex ℝ (c x))
    (h : ∀ x ∈ s, ∃ f, P.SmoothSectionWithin n f s x ∧ ∀ᶠ y in 𝓝[s] x, f y ∈ c y) :
    ∃ f, P.SmoothSectionOn n f s ∧ ∀ x ∈ s, f x ∈ c x := by
  suffices ∃ f, ∀ x ∈ s, P.SmoothSectionWithin n f s x ∧ f x ∈ c x by
    simpa only [forall_and, SmoothSectionOn] using this
  refine convexGlue n (fun x f ↦ P.SmoothSectionWithin n f s x ∧ f x ∈ c x) ?_ ?_ ?_
  · rintro x hx f g ⟨hf, hm⟩ he
    exact ⟨hf.congr_of_eventuallyEq_of_mem he hx, (he.self_of_nhdsWithin hx).symm ▸ hm⟩
  · rintro x hx f g ⟨hf, hf'⟩ ⟨hg, hg'⟩ t ht ht'
    obtain ⟨ha, hb⟩ := ht'.self_of_nhdsWithin hx
    exact ⟨(hf.smul (smoothWithin_const.sub ht)).add (hg.smul ht),
      hc x hx hf' hg' (sub_nonneg.mpr hb) ha (sub_add_cancel ..)⟩
  · intro x hx
    obtain ⟨f, hf, hm⟩ := h x hx
    exact ⟨f, (hf.eventually (hP x hx)).and hm⟩

lemma Regular.exists_smoothSection_mem_convex [LindelofSpace X] (hP : P.Regular n)
    (hc : ∀ x, Convex ℝ (c x))
    (h : ∀ x, ∃ f, P.SmoothSectionAt n f x ∧ ∀ᶠ y in 𝓝 x, f y ∈ c y) :
    ∃ f, P.SmoothSection n f ∧ ∀ x, f x ∈ c x := by
  have : LindelofSpace (univ : Set X) := isLindelof_iff_lindelofSpace.mp isLindelof_univ
  have hP' : P.RegularOn n univ := fun x _ ↦ hP x
  simpa only [smoothSectionOn_univ, mem_univ, true_implies] using
    hP'.exists_smoothSectionOn_mem_convex (fun x _ ↦ hc x) (fun x _ ↦ by rw [nhdsWithin_univ]; exact h x)

end Yamabe.Manifolds.Bundle

end

end

end OAI
