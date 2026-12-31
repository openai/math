module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment
public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook

/-!
# Raw sighting through a capsule viewport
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

namespace Store

def range (s : Store sites S) (n : ℕ) : Set (Σ i, sites i) :=
  {x | x.2 ∈ s.tier x.1 n}

def fare (s : Store sites S) (a : S → ℝ) : (Σ i, sites i) → ℝ :=
  fun x => a (s.tag x.1 x.2)

def ticket (s : Store sites S) (a : S → ℝ) (n : ℕ) : (Σ i, sites i) → ℝ :=
  (s.range n).indicator (s.fare a)

/-- The viewport window can fit the gear window. -/
def Fits (s : Store sites S) (g : I → Gear) (v : Viewport U) : Prop :=
  ∀ᶠ i in U.f, (g i).c.W ≤ v.W i ∧ v.width i = s.width i

end Store

namespace Shipment

abbrev Short (c : Capsule C sites) (g : I → Gear) :=
  ∀ i, Sb (win (g i).c.W (c.bundle i))

abbrev Long (c : Capsule C sites) (v : Viewport U) :=
  ∀ i, Sb (c.bus v i)

variable {g : I → Gear} {B : ∀ i, (g i).N} {c : Capsule C sites}

def sp (m : Shipment g B c) (A : Short c g) : Plate g B :=
  fun i => (m.label i).sp (A i)

def slit (c : Capsule C sites) (v : Viewport U) (g : I → Gear) (i : I) :
    Mor (win (g i).c.W (c.bundle i)) (c.bus v i) :=
  if h : (g i).c.W ≤ v.W i then up (c.bundle i) h else 0

def enlarge (v : Viewport U) (A : Short c g) : Long c v :=
  fun i => (slit c v g i).push (A i)

def crop {v : Viewport U} (g : I → Gear) (X : Long c v) : Short c g :=
  fun i => (slit c v g i).pull (X i)

end Shipment
end OAI.NumberTheory.Langlands.LatticeModifications.Epic
