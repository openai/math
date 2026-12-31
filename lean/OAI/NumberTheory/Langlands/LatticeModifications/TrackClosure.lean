module

public import OAI.NumberTheory.Langlands.LatticeModifications.RadialAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Silver
import OAI.NumberTheory.Langlands.LatticeModifications.TrackShort
import OAI.NumberTheory.Langlands.LatticeModifications.RepClosed
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed
import OAI.NumberTheory.Langlands.LatticeModifications.DictionaryClosed
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure

/-! Mosaic mint pose library. Relative proof in `TrackShort`. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

theorem radial : HaveRadial := by
  exact @haveRadial haveDictionary haveBridge haveRep haveKinematics'

attribute [scoped instance] radial

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Concrete

theorem HaveSilver.proved : HaveSilver := by
  exact @haveSilver haveBridge haveRep haveKinematics'

end OAI.NumberTheory.Langlands.LatticeModifications
