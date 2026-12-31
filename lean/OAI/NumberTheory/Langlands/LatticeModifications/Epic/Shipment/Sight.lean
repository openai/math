module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Store.Tickets

/-!
# Seeing Era cuts through a viewport
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Mirror

variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LengthComplete (C i)]
variable {sites : I → Type}


open Filter
open scoped Ac Topology

variable {S : Type*} {U : UFrame I}

namespace Shipment

variable [Serre.Available.{0}]

variable {g : I → Gear} {B : ∀ i, (g i).N} {c : Capsule C sites}
variable {s : Store sites S} {v : Viewport U}

abbrev Pic (c : Capsule C sites) (v : Viewport U) :=
  (c.sound v).Pic (c.bus v)

/-- Short minting of the viewport picture yields this Era plate. -/
def Captures (m : Shipment g B c) (v : Viewport U)
    (X : Pic c v) (E : Plate g B) : Prop :=
  ∃ A : Short c g, (c.sound v).Shows (enlarge v A) X ∧
    ∀ᶠ i in U.f, m.sp A i = E i

end Shipment
end OAI.NumberTheory.Langlands.LatticeModifications.Epic
