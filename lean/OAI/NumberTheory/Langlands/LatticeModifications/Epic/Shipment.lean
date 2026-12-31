module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Stamp
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusCapsule

/-!
# Crate from a capsule
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Mirror

variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LengthComplete (C i)]
variable {sites : I → Type}

/-- Coupon settings: tiers, locations, gauge unit. -/
structure Store (sites : I → Type) (S : Type*) where
  tier (i : I) : ℕ → Set (sites i)
  tag (i : I) : sites i → S
  width : I → ℝ
  width_pos (i) : 0 < width i

variable {S : Type*}

/-- Shipping, specified independently of the gauge and timing. -/
structure Shipment (g : I → Gear) (B : ∀ i, (g i).N) (c : Capsule C sites) where
  label : ∀ i, Stamp (g i) (B i) (c.bundle i)

namespace Shipment

variable {g : I → Gear} {B : ∀ i, (g i).N} {c : Capsule C sites}
variable (m : Shipment g B c) (s : Store sites S)

def stall (i) : Stall (g i) S (B i) where
  Pose := sites i
  tier := s.tier i
  tag := s.tag i
  seed := fun x => (m.label i).red (c.cut i x)
  width := s.width i
  mass := (m.label i).factor * c.mass i
  unit := (m.label i).factor * c.unit i
  width_pos := s.width_pos i
  mass_pos := mul_pos (m.label i).pos (c.mass_pos i)
  unit_pos := mul_pos (m.label i).pos (c.unit_pos i)

def crate (U : UFrame I) : Crate U g S B := ⟨m.stall s⟩

end Shipment

end OAI.NumberTheory.Langlands.LatticeModifications.Epic
