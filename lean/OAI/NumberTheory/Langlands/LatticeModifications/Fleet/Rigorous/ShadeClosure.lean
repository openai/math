module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Shade
public import OAI.NumberTheory.Langlands.LatticeModifications.Feedback
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.DetectorAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Length
public import OAI.NumberTheory.Langlands.LatticeModifications.RipeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.DeskLaw
public import OAI.NumberTheory.Langlands.TangentAPI
import OAI.NumberTheory.Langlands.LatticeModifications.ArchLawProof
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.ShadeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Mesh.PanoramaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.MarqueeClosure

/-!
# Closing the shutters
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Compression Mesh EN

public theorem Fleet.Rigorous.shutters [GenericKit.{0}] [VelocityKit.{0}]
    [ResidueKit.{0}] [BT.AptAPI.{0}] [TangentAPI.{0,0}]
    [ShellAPI] [ShellBaseAPI] [SpliceAPI] [RipeAPI]
    [RealAPI] [ReadAPI] [DetectorAPI] [ThermalAPI]
    [FeedbackKit] [DeskAPI]
    {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {f : Fleet R p}
    (hf : f.Rigorous) : f.Shutters := by
  exact Fleet.shutters_of hf (FeedbackKit.feedback f hf) hf.archLaw hf.marquee panoramaAPI

end OAI.NumberTheory.Langlands.LatticeModifications
