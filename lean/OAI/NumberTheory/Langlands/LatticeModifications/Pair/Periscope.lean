module

public import OAI.NumberTheory.Langlands.Stored.Active
public import OAI.NumberTheory.Langlands.ActionA.ModData

/-!
# Periscope

Low-level interface from performance construction to pairing.
A single atom reading the action on a seed. We need explicit
realization of active lifts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open ActionA

variable {S E C : Ac.{0}} [Tensor S]

/-- Static naked reading. -/
structure Periscope (F : AF S E) (x : ActionA C S) (y : ActionA E S) (seed : C) where
  view : AF C E
  wire : S
  read : IsoA (F wire) (view seed)
  act : x.ModData y view

namespace Periscope

variable {F : AF S E} {x : ActionA C S} {y : ActionA E S} {seed : C}

/-- Reading on the seed with a spectator `a`. -/
def go (t : Periscope F x y seed) (z : (regular S).ModData y F) (a : S) :
    IsoA (F (t.wire ⊗ₒ a)) (t.view (x seed a)) :=
  (z.move _ _).symm.trans (((y.right a).iso t.read).trans (t.act.move seed a))

variable {I : Type*} (v : I → Periscope F x y seed) (z : (regular S).ModData y F)

/-- Simultaneous reading of a lift as left-whiskering indicated active. -/
def Reads (A : Active F) {a b : S} (p : Mor (F a) (F b)) (f : Mor (x seed a) (x seed b)) : Prop :=
  ∀ i, ((v i).go z a).hom ≫ₐ (v i).view.map f =
    A.wl (v i).wire p ≫ₐ ((v i).go z b).hom

/-- Key lifting property. Every active arrow supported in the region
has a witness upstairs, realized simultaneously on these periscopes. -/
def Static {T : Store.{0}} {A : Active F} (d : Stored T A) (r : T.Region) : Prop :=
  ∀ {a b : S} (p : Mor (F a) (F b)), d.Supports r p → ∃ f, Reads v z A p f

/-- Detection, restricted to seed arrows. -/
def Detects : Prop :=
  ∀ {a b : S} {f g : Mor (x seed a) (x seed b)},
    (∀ i, (v i).view.map f = (v i).view.map g) → f = g

end Periscope
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
