module

public import OAI.NumberTheory.Langlands.Equip
public import OAI.NumberTheory.Langlands.Reading.Coset
public import Mathlib.Data.Matrix.Mul

/-!
# A stripe of digits following a prefix

`s : Stripe Ω X` over a finite alphabet gives a prefix reading `s.base` and a coordinate
`s.x : Ω → X`, such that the outcome pair is uniform. For example, if the prefix records
some leading digits (possibly from each of several registers), and `x` records some next
digits, this holds as long as the next digits are uniform on each prefix cell.

For `X = κ → ι → R` (the stripe records vectors over a coefficient word ring, in one
or more independent replicas), `s.line r` and `s.coHyp c` read the prefix together with a
row-dot-product in each replica, respectively the prefix together with the stripe modulo a
column vector.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

structure Stripe (Ω X : Type) where
  base : Reading Ω
  x : Ω → X
  equip : Equip fun w ↦ (base.part.label w, x w)

namespace Stripe

variable {Ω X Y : Type}

/-- Read prefix and all coordinates. -/
def full (s : Stripe Ω X) : Reading Ω := s.equip.read

theorem full_same (s : Stripe Ω X) (w v : Ω) :
    s.full.part.same w v ↔ s.base.part.same w v ∧ s.x w = s.x v :=
  (Prod.mk.injEq ..).to_iff.trans (and_congr_left' Quotient.eq)

def map (s : Stripe Ω X) {f : X → Y} (hf : Equip f) : Stripe Ω Y where
  base := s.base
  x := f ∘ s.x
  equip := ((Equip.equiv (.refl _)).prodMap hf).comp s.equip

variable [Finite X]

/-- Extend the prefix by some of the stripe's digits. -/
def read (s : Stripe Ω X) (p : Reading X) : Reading Ω :=
  (s.map p.equip).full

theorem read_same (s : Stripe Ω X) (p : Reading X) (w v : Ω) :
    (s.read p).part.same w v ↔ s.base.part.same w v ∧ p.part.same (s.x w) (s.x v) :=
  (full_same ..).trans (and_congr_right' Quotient.eq)

section Word
variable {R ι κ : Type} [Fintype ι] [CommRing R]

/-- Vectors invisible to the row. -/
def rowKer (κ : Type) (r : ι → R) : AddSubgroup (κ → ι → R) where
  carrier := {v | ∀ k, r ⬝ᵥ v k = 0}
  zero_mem' _ := dotProduct_zero _
  add_mem' h h' k := by rw [Pi.add_apply, dotProduct_add, h, h', add_zero]
  neg_mem' h k := by rw [Pi.neg_apply, dotProduct_neg, h, neg_zero]

/-- Vectors aligned with column. -/
def colSpan (κ : Type) (c : ι → R) : AddSubgroup (κ → ι → R) where
  carrier := {v | ∀ k, ∃ a : R, v k = a • c}
  zero_mem' k := ⟨0, (zero_smul _ _).symm⟩
  add_mem' h h' k := by
    obtain ⟨a, ha⟩ := h k
    obtain ⟨b, hb⟩ := h' k
    exact ⟨a + b, by rw [Pi.add_apply, ha, hb, add_smul]⟩
  neg_mem' h k := by
    obtain ⟨a, ha⟩ := h k
    exact ⟨-a, by rw [Pi.neg_apply, ha, neg_smul]⟩

variable [Finite κ] [Finite R] (s : Stripe Ω (κ → ι → R))

def line (r : ι → R) : Reading Ω := s.read (.coset (rowKer κ r))

theorem line_same (r : ι → R) (w v : Ω) :
    (s.line r).part.same w v ↔ s.base.part.same w v ∧ ∀ k, r ⬝ᵥ s.x w k = r ⬝ᵥ s.x v k := by
  rw [line, read_same, Reading.coset_same]
  apply and_congr_right'
  change (∀ k, r ⬝ᵥ (s.x w k - s.x v k) = 0) ↔ _
  simp only [dotProduct_sub, sub_eq_zero]

def coHyp (c : ι → R) : Reading Ω := s.read (.coset (colSpan κ c))

theorem coHyp_same (c : ι → R) (w v : Ω) :
    (s.coHyp c).part.same w v ↔ s.base.part.same w v ∧
      ∀ k, ∃ a : R, s.x w k - s.x v k = a • c := by
  rw [coHyp, read_same, Reading.coset_same]
  rfl

end Word
end Stripe
end OAI.NumberTheory.Langlands
