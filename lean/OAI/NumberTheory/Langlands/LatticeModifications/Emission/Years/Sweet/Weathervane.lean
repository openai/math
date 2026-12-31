module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Summer
public import OAI.NumberTheory.Langlands.Lee
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.RivetTest
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-!
# Reading wind direction from the year liner
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open PIT Supply

attribute [local instance] SummerLaw.canvas SummerLaw.cast

theorem Sweet.windward
    {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] [SummerLaw] [Rollout.Tools]
    {I : Type} {S : Theme I} {U : UFrame I} {x : Years K S} {F : Face} {m : S.Records}
    (h : x.Sweet U F m) (c : Seal.Mode) :
    x.Windward U F m c := by
  obtain ⟨_, p⟩ := h.production
  obtain ⟨_, scan⟩ := p.valid.scan c
  exact Folio.Liner.rivet h.liner_bare.toTracks scan

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
