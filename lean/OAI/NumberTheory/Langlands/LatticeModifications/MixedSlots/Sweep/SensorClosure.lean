module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep.Sensor
public import OAI.NumberTheory.Langlands.LatticeModifications.StageAPI
import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep.Canopy
import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep.Potential
import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Prep
import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Cut
import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Spray
import OAI.NumberTheory.Langlands.LatticeModifications.Campus.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
import OAI.NumberTheory.Langlands.Digit.ShellClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.SnapshotClosure
import OAI.AlgebraicGeometry.Langlands.Berk.Cp
import OAI.AlgebraicGeometry.Langlands.Berk.CurveClosure
import OAI.NumberTheory.Langlands.Fr.FramedClosure
import OAI.NumberTheory.Langlands.Fr.ClaspExact
import OAI.NumberTheory.Langlands.Fr.RibbonExact
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourSeason
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourChart
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed

/-!
# Sensor closure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

namespace Sweep

open AlgebraicGeometry.Langlands ArithmeticIntersections

variable {a : Trial w} [GenericKit.{0}] [VelocityKit.{0}] [LMS.CompletionTheory.{0}]
  {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}

theorem sensors (hr : f.Rigorous) (run : f.Runs) (x : Audition a f) :
    Sensors x := by
  have := Campus.Close.feedbackKit
  have := ShellProof.shellAPI
  have := Compression.Closure.thermalNaturalAPI
  have := Compression.Closure.finiteAPI
  have := Compression.Closure.readAPI
  have := Compression.Closure.actAPI
  have := Digit.shellAPI
  have := Reel.snapshotAPI
  have := Crop.PrepAPI.proved
  have := Crop.KnifeAPI.proved
  have := Crop.StuntAPI.proved
  have := haveTrajectory
  have := haveBridge
  have := Berk.curvesAPI
  have := Berk.curves_tilt p
  have := Gale.meterAPI
  have : Gale.RowAPI := by
    refine Gale.rowAPI_of (fun p => ?_) (fun p => Fr.shapeAPI _)
    have := Fr.api p
    have := Fr.ribbonAPI p
    exact Fr.claspAPI p
  exact (potable hr run x).sensors

end Sweep
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
