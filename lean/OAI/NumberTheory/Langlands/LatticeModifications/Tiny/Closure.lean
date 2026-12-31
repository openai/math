module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Kit
import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Theorem
import OAI.NumberTheory.Langlands.Probe.Skirt
import OAI.NumberTheory.Langlands.Curtain
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePush
import OAI.NumberTheory.Langlands.LatticeModifications.CloseMint
import OAI.NumberTheory.Langlands.Probe.Closure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

attribute [local instance] DG.roofLaw havePushLaw haveMintLaw

open Filter
public theorem kit : Kit := by
  apply theorem_of
  -- as in Rees.Remit, probeHighLaw
  intro σ _ d p h
  refine (Probe.spec ℚ d).resolves_curtain (Probe.resolvesOn d p ?_)
  change ∀ᶠ a in Filter.atTop, p (Probe.bundle d a) at h
  obtain ⟨a,h⟩ := Filter.eventually_atTop.mp h
  exact ⟨a,fun x => h x.level⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
