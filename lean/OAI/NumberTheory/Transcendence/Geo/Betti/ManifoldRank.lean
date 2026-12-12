module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Integration
public import OAI.NumberTheory.Transcendence.Geo.Betti.Trace

/-! # Top Betti rank for a compact complex manifold -/

public section

open TopologicalSpace

namespace OAI.NumberTheory.Transcendence.Betti

open Analytic

variable {X : Type} [TopologicalSpace X] [Plots X]

lemma BettiRegular.manifold [CManifold X] [MetrizableSpace X] : BettiRegular X := by
  apply of_local
  intro x
  obtain ⟨e,hx⟩ := hasDim_cdim x
  exact ⟨e.source,e.open_source,hx,
    (BettiRegular.normed.isOpen e.open_target).homeomorph e.toHomeomorphSourceTarget.symm⟩

theorem ManifoldTopRank.assemblyStep [TracePurity] : ManifoldTopRank := by
  intro X _ _ _ _ _ d dim K _
  have := dim.cManifold
  have := CManifold.metrizableSpace_of_lindelof X
  exact (LinearEquiv.ofBijective _ (compactTrace_bijective K .manifold dim)).finrank_eq.trans
    (Module.finrank_self _)

end OAI.NumberTheory.Transcendence.Betti
