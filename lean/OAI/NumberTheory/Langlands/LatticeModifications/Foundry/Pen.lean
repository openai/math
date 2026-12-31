module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Writable
public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.WT

/-!
# Horizontal writing criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Supply Dust

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {W : WireSys B.N}

open Fabric

namespace Foundry

/-- A horizontal category of ink. -/
structure Pen (g : Foundry B S) (W : WireSys B.N) where
  N : Ac.{0}
  [tensor : Tensor N]
  H : TFun B.N.op N
  T : WireSys N
  e : W.op.Emb (T.pull H)
  mass : (T.pull H).mass = g.rank
  write : Writable H T
  strict : (weight T).Strict
  ready : g.Ready
  fuel : g.Reserve
  independent : W.Independent

attribute [instance] Pen.tensor

end Foundry

end OAI.NumberTheory.Langlands.LatticeModifications
