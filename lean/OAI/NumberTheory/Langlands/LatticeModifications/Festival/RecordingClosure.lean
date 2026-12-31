module

public import OAI.NumberTheory.Langlands.LatticeModifications.Playlist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyGood
import OAI.NumberTheory.Langlands.LatticeModifications.Festival.Recording
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.LightClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Eval

namespace OAI.NumberTheory.Langlands.LatticeModifications.Festival

open Compression
open ArithmeticIntersections Arith Meters

public theorem recorded_of_valid {B : Base} {T : PlaceTower} {p : Nat.Primes}
    {K : LabelKit} {R : RateAtlas K} [HaveSys] [LengthComplete B.R.G]
    (f : Festival B T R) [f.sky.Good]
    {E r} (hm : f.screen.Valid E r 1)
    (hr : ∀ (w : PosReal) A, r (R w A) = w * Physical.rate A)
    (hp : p ∈ E)
    (hc : f.Calibrated p) : f.Recorded p := by
  let : Digit.API := Digit.api
  let : LightAPI := Compression.lightAPI
  let : PlayedAPI := ShellProof.playedAPI
  let : ShellAPI := ShellProof.shellAPI
  let : RipeAPI := ShellProof.ripeAPI
  let : SpliceAPI := Compression.Closure.spliceAPI
  let : ThermalAPI := Compression.Closure.thermalAPI
  let : ThermalNaturalAPI := Compression.Closure.thermalNaturalAPI
  let : EvalAPI := @Compression.evalAPI Compression.Closure.finiteAPI
    Compression.Closure.actAPI Compression.Closure.thermalNaturalAPI
    Compression.Closure.realAPI Compression.Closure.readAPI Compression.Closure.rayAPI
  intro Leg _ c h
  exact (recorded_law f (tracks f hm hr hp) hc) h

end OAI.NumberTheory.Langlands.LatticeModifications.Festival
