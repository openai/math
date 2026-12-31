module

public import OAI.NumberTheory.Langlands.HilbRep.Basic

/-!
# Isometric embeddings of representations
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G] {π σ : HilbRep G}

lemma Intertwines.surjective_isometry [Nontrivial π] {e : π →ₗᵢ[ℂ] σ}
    (he : π.Intertwines σ e) (hi : σ.Irred) : Function.Surjective e := by
  have hd : DenseRange e := he.denseRange (L := e.toContinuousLinearMap) hi (by
    obtain ⟨x, hx⟩ := exists_ne (0 : π)
    intro h
    exact hx (e.injective (by rw [map_zero]; exact DFunLike.congr_fun h x)))
  exact fun y => (e.isometry.isClosedEmbedding.isClosed_range.closure_eq.le (hd y))

lemma Intertwines.isIso_of_isometry [Nontrivial π] {e : π →ₗᵢ[ℂ] σ}
    (he : π.Intertwines σ e) (hi : σ.Irred) : π.IsIso σ :=
  ⟨LinearIsometryEquiv.ofSurjective e (he.surjective_isometry hi), he⟩

end OAI.NumberTheory.Langlands.HilbRep
