module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.KitTheory.BuildAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Meter
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Medal
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Price
public import OAI.NumberTheory.Langlands.FundamentalCurve.StrongMask
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Scope
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Dealer
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Mixed

/-!
# Kit assembly
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Ambient R] {t : VTape R G}

theorem kit [VolumeGeometry] [StrongMaskGeometry] [T2Space G] [SecondCountableTopology G]
    [Serre.Available.{0}] [StripeReturn R]
    {m} (ht : t.k.Good t.s m) (v : t.Valid) (net : Network t)
    {p W a} (hw : t.Wave p W a) (ha : 1 ≤ a) :
    HasKit (ModeAlg.ofTimeMode p ha) t.s.D (ModeAlg.piOfTimeMode p ha) := by
  obtain ⟨V,laws,r⟩ := VolumeGeometry.exists_volume ht hw
  choose deck deal using fun i : Tick ↦
    exists_deal v (StrongMaskGeometry.hasMasksStrong ht hw) i.pos
  let T : System t := ⟨p,a,ha,W,hw.toExactWaves,V,laws,r,laws.mixed,deck,deal⟩
  let : Ready t := ⟨v⟩
  obtain ⟨B,h⟩ := medal T
  exact ⟨Tick,clock,palette T,scene T,meter T,B,radar T,
    inferInstance,meter_sound T,h,radar_sound T⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
