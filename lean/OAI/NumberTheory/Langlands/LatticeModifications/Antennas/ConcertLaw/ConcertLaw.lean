module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.LowerLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.HornLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.PipeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.FlatLaw

/-! # Concert laws -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open _root_.CategoryTheory DG Emission Supply PIT

class ConcertLaw : Prop extends LowerLaw, FlatLaw where
  horns : HornLaw
  pipes : PipeLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
