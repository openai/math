module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Canopy
public import OAI.NumberTheory.Langlands.LatticeModifications.Physical

/-!
# Score interface in a deployment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open ArithmeticIntersections Arith

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]

def roster (W : Atrium S) [W.Physical] (p : Nat.Primes) (e : (W.B.prime p).Eval) :
    (W.fleet p).Single where
  C := (W.act p e).R.C
  D := (W.singer p e).vox
  has := (W.member p e).has

def Shadows (W : Atrium S) [W.Physical] : Prop :=
  ∀ (p : Nat.Primes), S.Strong p → ∀ l : S.Scope p, Shadow (roster W p) l

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
