module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Early
public import OAI.NumberTheory.Langlands.FundamentalCurve.PicardHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Consequences

/-!
# Hecke GRH (zero location) already follows from Wave + PicardTrace
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open FundamentalCurve

theorem picard_unitaryGRH [HaveBase] [HaveTower] [HaveWave] [HavePicardTrace]
    [Wave.FieldAPI] [EulerData.ResidueTheory] [GlobalTate] :
    UnitaryGRH := by
  obtain ⟨B,hB⟩ := HaveBase.valid
  obtain ⟨T,hT⟩ := HaveTower.valid B
  exact unitaryGRH_of_picard T.K

end OAI.NumberTheory.Langlands.HeckeLFunctions
