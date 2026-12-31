module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Opal
public import OAI.NumberTheory.Langlands.LatticeModifications.OrthoTint
public import OAI.NumberTheory.Langlands.LatticeModifications.Gem
public import OAI.NumberTheory.Langlands.LatticeModifications.SinglePin

import OAI.NumberTheory.Langlands.LatticeModifications.StuccoProof
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Rigorous.OpalProof
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Rigorous.GemProof
import OAI.NumberTheory.Langlands.LatticeModifications.TintProof
import OAI.NumberTheory.Langlands.LatticeModifications.PinLaw
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.SeedClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.TilingProof
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil.AnvilAhead
import OAI.NumberTheory.Langlands.LatticeModifications.Campus.Close.Closure
import OAI.NumberTheory.Langlands.MixClosure

/-!
# Closure for orthogonal pricing

Composition from local proofs and imported closures.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloseBox

attribute [local instance]
  pinSupply haveTrajectory Plaque.tiling
  Campus.Close.feedbackKit mixAPI scaleScoreAPI

universe u
variable {F : Type} [Field F] [NumberField F]

theorem stucco (S : FieldSetup F) : HasStucco.{u} S := by
  exact hasStucco S.okLie

variable [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {f : Fleet R p}
  (rig : f.Rigorous) {S : FieldSetup F} (l : S.Scope p)

include rig

theorem opal [Serre.Available.{u}] : Fleet.Opal.{u} f l := by
  exact rig.opal (clarity rig l) FieldSetup.Scope.Quake.Anvil.ahead (radial rig S)

theorem tint [Serre.Available.{u}] : Fleet.Tint.{u} f l := by
  exact rig.tint (FeedbackKit.feedback f rig) (clarity rig l)

theorem gems : Fleet.Gems.{u} f l := by
  exact rig.gems (clarity rig l) (flaps rig l)

theorem singlePinLaw [Serre.Available.{0}] : f.SinglePinLaw l := by
  exact rig.singlePinLaw S.okLie (wings rig l)

end OAI.NumberTheory.Langlands.LatticeModifications.CloseBox
