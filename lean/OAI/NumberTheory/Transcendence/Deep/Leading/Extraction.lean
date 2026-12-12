module

public import OAI.NumberTheory.Transcendence.Deep.Leading.ExtractProof
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeComparison

public section

namespace OAI.NumberTheory.Transcendence.Geo

theorem Extraction.assemblyStep [Resolution] [SnPair.ProjectiveInputs] [LogGammaInj]
    [HodgeComparison] : Extraction :=
  extraction_of_facts fun s => {
    unit := qiso_dRFunit s
    injective := fun A => A.injective_incD s
    injectiveLog := fun S i p => Cell.injective_Loginc s i p S
  }

end OAI.NumberTheory.Transcendence.Geo
