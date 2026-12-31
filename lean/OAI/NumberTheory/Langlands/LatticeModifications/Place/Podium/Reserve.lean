module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.PlaceActual
public import OAI.NumberTheory.Langlands.Spigot
public import OAI.NumberTheory.Langlands.TensorOp

/-!
# Resource fields
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac

open ArithmeticShtukas.Showroom EN
variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} {p : Nat.Primes}

namespace Podium

variable (d : Podium B)

/-- The alignment of the year placement with the costumer. -/
def Aligned (r : B.N.op → ℝ) : Prop :=
  ∀ X : B.N.op, d.A.W.rank (d.emb X.unop) = r X

structure Rent : Prop where
  seeds : d.A.S.Bank d.seed
  tests : d.A.S.Bank d.test
  separate : Disjoint d.seed d.test
  room : d.A.S.Bank (d.seed ⊔ d.test)ᶜ
  supply : Spigot.Supply (fun X : d.A.N.op => d.A.W.rank X.unop)

end Podium
end OAI.NumberTheory.Langlands.LatticeModifications.Place
