module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.ScopeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.FastenLaw.Fasten
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.DaylightProof
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.SaddleProof

/-! # Scope law assembly -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Antennas

theorem turnLaw [FastenLaw] : TurnLaw where
  fixture g _ h :=
    let ⟨_,_,a,b,j,c⟩ := h
    FastenLaw.overlay a b j c g .direct

theorem scopeLaw [MicLaw] [RailLaw] [BeamLaw] [FastenLaw] [EnlargeLaw] [BareLaw] :
    ScopeLaw where
  toMicLaw := inferInstance
  toBeamLaw := inferInstance
  toRailLaw := inferInstance
  toSaddleLaw := saddleLaw
  toDaylightLaw := daylightLaw
  toTurnLaw := turnLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
