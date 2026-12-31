module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment
public import OAI.CategoryTheory.Langlands.ReductionTail

/-!
Unminted passive capsule purchases.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Filter Mirror
open scoped Ac Topology

variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LengthComplete (C i)]
variable {sites : I → Type} {S : Type*}

/-- Passive, unminted store at unit rate. -/
structure Mine (c : Capsule C sites) (S : Type*) where
  tier (i : I) : ℕ → Set (sites i)
  tag (i : I) : sites i → S

abbrev Nugget (c : Capsule C sites) (W : I → ℝ) :=
  ∀ i, Sb (win (W i) (c.bundle i))

namespace Mine

open CategoryTheory.Langlands

variable {c : Capsule C sites}
variable (s : Mine c S) (U : UFrame I) (W : I → ℝ)

def store : Store sites S where
  tier := s.tier
  tag := s.tag
  width _ := 1
  width_pos _ := zero_lt_one

def bill (a : S → ℝ) (i : I) (x : sites i) : Sb (win (W i) (c.bundle i)) :=
  genTail (W i) (a (s.tag i x)) (c.cut i x)

/-- Every tier every coupon missed by little relative to coupon's own scale. -/
def Catches (a : S → ℝ) (E : Nugget c W) : Prop :=
  ∀ n ε, 0 < ε → ∀ᶠ i in U.f, ∀ x ∈ s.tier i n,
    gap (s.bill W a i x) (E i) ≤ ε * c.mass i

def Reaches (s : Mine c S) (U : UFrame I) (W : I → ℝ) (a : S → ℝ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n, ∃ B : ℝ, 0 ≤ B ∧
    ∀ᶠ i in U.f, ∃ l : Finset (sites i), (∀ x ∈ l, x ∈ s.tier i n) ∧
      l.card * c.mass i ≤ B * c.unit i ∧
      (r - ε) * c.unit i ≤ rk (l.sup (s.bill W a i))

def Price (a : S → ℝ) (r : ℝ) : Prop :=
  (∃ E, s.Catches U W a E ∧ Tendsto (fun i => rk (E i) / c.unit i) U.f (𝓝 r)) ∧
  s.Reaches U W a r

end Mine

def Admits (U : UFrame I) (W : I → ℝ) (a : S → ℝ) : Prop :=
  0 ≤ a ∧ ∃ t : ℝ, 0 ≤ t ∧ (∀ x, a x ≤ t) ∧ ∀ᶠ i in U.f, t ≤ W i

namespace Shipment

variable {g : I → Gear} {B : ∀ i, (g i).N} {c : Capsule C sites}

abbrev depth (g : I → Gear) : I → ℝ := fun i => (g i).c.W

def coin (m : Shipment g B c) (E : Nugget c (depth g)) : Plate g B :=
  fun i => (m.label i).sp (E i)

end Shipment

end OAI.NumberTheory.Langlands.LatticeModifications.Epic
