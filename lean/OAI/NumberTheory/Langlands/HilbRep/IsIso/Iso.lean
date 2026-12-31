module

public import OAI.NumberTheory.Langlands.HilbRep.Iso
public import OAI.NumberTheory.Langlands.HilbRep.SmoothTo

/-!
# Dense smooth intertwiners from equivalences
-/

public section

namespace OAI.NumberTheory.Langlands.HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  {π σ : HilbRep G}

lemma IsIso.smoothTo (h : π.IsIso σ) : π.SmoothTo σ := by
  obtain ⟨e, he⟩ := h
  exact ⟨smoothIso e he, (smoothIso e he).surjective.denseRange, smoothIso_sρ e he⟩

end OAI.NumberTheory.Langlands.HilbRep
