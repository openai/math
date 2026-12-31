module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.SeparationAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.DetectionAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Interface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.StampAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Hits
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.EchoProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.TaxProof

/-!
# Seed stitching
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open Optimization.Langlands

open ArithmeticIntersections Arith

theorem seedJoin [AxesAPI] [StampAPI] [HaveCanSpec]
    (pack : Thermal.Packing.{0}) (sep : HaveSeparation) (det : HaveDetection) :
    SeedAPI := by
  constructor
  intro B _ _ _ r G _ _ S σ g n b
  apply det r S σ g n
  exact beaconHits (fun p => taxKit p)
    (fun a h => ⟨AxesAPI.law r h.le, AxesAPI.local_law r a⟩)
    g n (echo pack) (sep r) b

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
