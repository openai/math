module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Admits.Projection
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Inlet

/-!
# Restricting the paid signal to the bare inventory
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel
open _root_.CategoryTheory DG Emission

set_option backward.isDefEq.lazyProjDelta false

open PIT
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D] {e : D → Prop}
variable {D' : Type} [AddCommGroup D'] {e' : D' → Prop}
variable {x : Lot K I} {y : Lot K J}
variable [Serre.Available.{0}] {b : x.U.Branch y.U} {P : Projector x y b}
variable {h : P.Admits} {C : Type} [Category C]
    {R : (x.seeds e').Rep C} {S : (y.seeds e').Rep C}
    (c : (h.signal e').Carry (R.pre (x.take e')) (S.pre (y.take e')))

/-- Like `Signal.Carry.yaw`, in the other order of restriction. -/
def restrict (g : Graph.Map (relief e) (relief e')) :
    (h.signal e).Carry
      ((R.pre ((Graph.Map.id _).box g)).pre (x.take e))
      ((S.pre ((Graph.Map.id _).box g)).pre (y.take e)) where
  iso i := c.iso (i.1,g.obj i.2)
  isIso f := by
    have := c.isIso (((Graph.Map.id x.core.graph).box g).map f)
    cases f <;> exact this
  commute f := by
    have := c.commute (((Graph.Map.id x.core.graph).box g).map f)
    cases f <;> exact this

/-- Vertical relief arrows are carried. -/
theorem vertical_same {R : (x.core.seeds e).Rep C} {S : (y.core.seeds e).Rep C}
    (c : (h.signal e).Carry R S)
    (i : x.core.V) {u v} (d : (relief e).edge u v) :
    Same (R.map (.vertical i d) ≫ (c.iso (i,v)).hom)
      (S.map (.vertical (h.image i) d)) := by
  have q := c.commute
    (.vertical (G := x.core.graph) (H := relief e) i d) ()
  change 𝟙 _ ≫ _ = S.map (.vertical (h.image i) d) at q
  rw [Category.id_comp] at q
  exact Same.symm ⟨(c.iso (i,u)).symm, q.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
