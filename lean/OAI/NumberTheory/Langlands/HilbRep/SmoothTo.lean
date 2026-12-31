module

public import OAI.NumberTheory.Langlands.HilbRep.Vector

/-! # Dense smooth quotients -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]

/-- Existence of a continuous dense-range intertwiner on smooth spaces. -/
def SmoothTo (π σ : HilbRep G) : Prop :=
  ∃ T : π.Smooth →L[ℂ] σ.Smooth, DenseRange T ∧ ∀ g v, T (π.sρ g v) = σ.sρ g (T v)

lemma SmoothTo.refl (π : HilbRep G) : π.SmoothTo π :=
  ⟨ContinuousLinearMap.id _ _, denseRange_id, fun _ _ => rfl⟩

lemma SmoothTo.trans {π σ τ : HilbRep G} (h : π.SmoothTo σ) (h' : σ.SmoothTo τ) :
    π.SmoothTo τ := by
  obtain ⟨S, dS, eS⟩ := h
  obtain ⟨T, dT, eT⟩ := h'
  refine ⟨T.comp S, dT.comp dS T.continuous, fun g v => ?_⟩
  exact (congrArg T (eS g v)).trans (eT _ _)

end OAI.NumberTheory.Langlands.HilbRep
