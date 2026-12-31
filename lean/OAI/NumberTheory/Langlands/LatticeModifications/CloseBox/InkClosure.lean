module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Chronicle
public import OAI.NumberTheory.Langlands.LatticeModifications.SeedPaint
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Inquill

import OAI.NumberTheory.Langlands.LatticeModifications.Seed.InkProof
import OAI.NumberTheory.Langlands.LatticeModifications.Seed.PaintProof
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.SeedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close.EchoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close.IceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.AxisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.TilingProof

/-!
# Closure for lower pressure seed

Composition from local proofs and imported closures.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloseBox

attribute [local instance]
  pinSupply haveTrajectory Plaque.tiling

universe u
variable {F : Type} [Field F] [NumberField F]
variable [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {f : Fleet R p}
  (rig : f.Rigorous) {S : FieldSetup F} (l : S.Scope p)

include rig

private theorem season : Seed.Season f l where
  rig := rig
  rank h := h.rankLaw
  ok := S.okLie
  hh := l.heights
  axis := FieldSetup.Scope.Quake.axisAPI
  trade := Rates.Close.tradeLaw rig
  sh := shutters rig
  clarity := clarity rig l
  radial := radial rig S

theorem painter : Fleet.Painter.{u} f l := by
  exact (season rig l).painter

theorem chronicle : f.Chronicle l := by
  exact (season rig l).chronicle

theorem inquill : f.Inquill l := by
  exact (season rig l).inquill (Rates.Close.icing rig l)

theorem brisk : f.Brisk l := by
  exact (inquill rig l).brisk

end OAI.NumberTheory.Langlands.LatticeModifications.CloseBox
