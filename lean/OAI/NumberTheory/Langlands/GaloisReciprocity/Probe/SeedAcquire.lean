module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Plant
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Acquire

/-! # Obtaining the Plant hypothesis from Acquire -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open GlobalLanglandsGroup

theorem plant_acquire [PeriodRings] (K : Type) [Group K] [TopologicalSpace K]
    [GalCompact K] [HasLoc K] [Stabilizers K]
    [GeoAPI] [SmolderAPI] [IndFrobAPI] [LiftAPI K] [Acquire K] :
    Plant K := by
  apply plant
  intro F _ _ e ℓ _ ι X P h hs hsat hP ht
  simpa using (Acquire.matched h.geom hs h.wt hsat hP (by simpa))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
