module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Hut
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.OasisRig

/-!
# Hut from rig

The hut is a repackaging (ABI compatibility with Choreo files).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

open LatticeModifications Rush Lander Supply Emission Anchor Stereo Cuisine Tide
open Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}]
  {I J : Type} {V : UFrame J} {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  [Serre.Available.{0}] [VelocityKit.{0}]

open Oasis

abbrev _root_.OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Rig.hut (R : Rig s o l) : Hut s o l :=
  ⟨R.tailor, R.win, R.ask, fun w r => R.film r w⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
