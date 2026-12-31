module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PodiumReadout
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PodiumBalance
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.PodiumGrid

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak

open Podium

public theorem podium_proof [BUP.Law] [Price.PeakAPI] : PodiumLaw where
  settled v s o hv tiny real := by
    obtain ⟨_,read⟩ := readout v s o hv tiny real
    exact read.settled v o hv podium_interpolate

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
