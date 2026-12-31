module

public import OAI.NumberTheory.Langlands.LocDefs
public import OAI.NumberTheory.Langlands.Genuine
public import OAI.NumberTheory.Langlands.ProlongExists

/-! Canonical localization in the genuine case (after P6 local identification). -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [Stabilizers K] [FullLocal K] [FullLocalBasic K] [GenuineWeil K]

instance (priority := low) : HasLoc K where
  fin ι v := (Prolong.std K ι v).genuineLocFin
  inf ι v := (Prolong.std K ι v).locInf

lemma locFin_def (v : FinPlace F) :
    locFin K ι v = (Prolong.std K ι v).genuineLocFin := rfl

lemma locInf_def (v : InfinitePlace F) :
    locInf K ι v = (Prolong.std K ι v).locInf := rfl

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
