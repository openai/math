module

public import OAI.NumberTheory.Langlands.Meter.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Products of meters

These definitions apply in particular to meters valued in a standard Borel group.

Warning: The product of two meters is only specified when they are joint (in a complete
lattice and for standard Borel targets, equivalently when they commute). Thus in general
the product operation is **not** associative!
Use `x.HasMul y z` to mean the product is well-defined and equal to `z`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Meter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {G : Type*} [MeasurableSpace G]

instance [One G] : One (Meter α G) := ⟨const α 1⟩

instance [Inv G] [MeasurableInv G] : Inv (Meter α G) :=
  ⟨fun x ↦ x.map (·⁻¹) measurable_inv⟩

section
variable [Mul G] [MeasurableMul₂ G]

/-- Product of meters, only defined when they are joint. -/
instance : Mul (Meter α G) :=
  ⟨fun x y ↦ (x.prod y).map (fun p ↦ p.1 * p.2) measurable_mul⟩

/-- The meters `x` and `y` are joint and `x * y = z`. -/
structure HasMul (x y z : Meter α G) : Prop where
  joint : x.Joint y
  eq : x * y = z

lemma Joint.mul {x y : Meter α G} (h : x.Joint y) : x.HasMul y (x * y) := ⟨h, rfl⟩

end

end OAI.NumberTheory.Langlands.Meter
