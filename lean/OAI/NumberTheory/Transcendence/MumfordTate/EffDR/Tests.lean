module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Roof
public import OAI.NumberTheory.Transcendence.Geo.Deligne.CompareMaps
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiPull
import OAI.NumberTheory.Transcendence.Eff.Vector

/-! # Effective pullback tests via Betti -/

namespace OAI.NumberTheory.Transcendence.Effective

open Cell

public theorem EDRTests.assemblyStep [Geo.Comparison] [AnSA] [FullMapAPI]
    [CellAPI] [BettiCompute] : EDRTests where
  test := by
    eff_intro' K +_ +h X Y i f
    eff_obtain s := h
    simp only [pullD_injective_iff s, pullD_bijective_iff s, pullD_eq_iff s]
    eff

end OAI.NumberTheory.Transcendence.Effective
