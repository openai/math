module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Shade
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Brisk
public import OAI.NumberTheory.Langlands.LatticeModifications.Clarity
public import OAI.NumberTheory.Langlands.LatticeModifications.Flaps
public import OAI.NumberTheory.Langlands.LatticeModifications.Wings

import OAI.NumberTheory.Langlands.LatticeModifications.Pin.SupplyProof
import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Illuminate
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.RadialProof
import OAI.NumberTheory.Langlands.LatticeModifications.FlapsProof
import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Flown
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Campus.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Strict
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil.AnvilAhead
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Rigorous.ShadeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close.EchoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure.DetectClosure
import OAI.CategoryTheory.Langlands.Kits
import OAI.ArithmeticGeometry.Langlands.TangentClosure
import OAI.NumberTheory.Langlands.Fr.API.Full
import OAI.NumberTheory.Langlands.Digit.ShellClosure
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Closure for pricing/arch inputs

Composition from local proofs and imported closures.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloseBox

open ArithmeticGeometry.Langlands CategoryTheory.Langlands

attribute [local instance]
  haveTrajectory Campus.Close.feedbackKit haveBridge Pin.illuminate
  ShellProof.shellBaseAPI Digit.shellAPI
  residueKit tangentAPI ShellProof.shellAPI ShellProof.ripeAPI
  Compression.Closure.spliceAPI Compression.Closure.realAPI Compression.Closure.readAPI
  Compression.Closure.detectorAPI Compression.Closure.thermalAPI Rates.Close.deskAPI

universe u
variable {F : Type} [Field F] [NumberField F]

theorem pinSupply : Pin.Supply := by
  exact Pin.supply (fun _ => Fr.API.proved _) FieldSetup.Scope.Quake.Anvil.ahead

variable [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {f : Fleet R p}
  (rig : f.Rigorous) {S : FieldSetup F} (l : S.Scope p)

include rig

variable (S) in
theorem radial : f.IsRadial S := by
  exact Fleet.isRadial S (Rates.Close.tradeLaw rig) (Rates.Close.shops rig)

theorem clarity : f.Clarity l := by
  exact Fleet.Feedback.clarity (FeedbackKit.feedback f rig) l.kinematics l.heights

theorem shutters : f.Shutters := by
  exact rig.shutters

theorem flaps : f.Flaps l := by
  exact (shutters rig).flaps S.okLie l.kinematics l.heights

theorem wings : Fleet.Wings.{u} f l := by
  exact Seed.wings rig S.okLie (FieldSetup.ordered_open p) (flaps rig l)

end OAI.NumberTheory.Langlands.LatticeModifications.CloseBox
