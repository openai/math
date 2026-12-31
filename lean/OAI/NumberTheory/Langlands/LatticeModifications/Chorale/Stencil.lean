module

public import Mathlib.Data.Matrix.Mul
public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Voice

/-!
# Product packets and directional stencils

A stencil with planes below or meeting the packet gives the allowed
neighbors for a fee ascent: their prices do not jump ahead inside the packet.

At a stage we allow one slack in docking tags and given neighbors:
simultaneous bounds at a more liberal score (same fee) and at a higher fee
(same score).

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Chorale

open Filter Set
open scoped Topology

set_option autoImplicit false

/-- A product packet. -/
structure Pkt (S A : Type) where
  v : S × A → ℝ
  nonneg : 0 ≤ v
  a : ℝ
  pos : 0 < a

namespace Pkt
variable {S A : Type} [Fintype A]

def pool (p : Pkt S A) :=
  {x | p.v ≤ x ∧ ∀ k, ∑ i, (x (k,i) - p.v (k,i)) ≤ p.a}

def size [Fintype S] (p : Pkt S A) :=
  (p.a ^ Fintype.card A / (Fintype.card A).factorial) ^ Fintype.card S

end Pkt

/-- Fee neighbor stencil. -/
structure Stencil (ι : Type) where
  step : ℝ
  pos : 0 < step
  neighbors : Finset ((ι → ℝ) × ℝ)

instance {ι : Type} : Inhabited (Stencil ι) := ⟨⟨1, one_pos, ∅⟩⟩

def Pkt.Fits {S A : Type} [Fintype S] [Fintype A]
    (p : Pkt S A) (s : Stencil (S × A)) :=
  ∀ r ∈ s.neighbors, ∀ x ∈ p.pool, r.2 ≤ r.1 ⬝ᵥ x


/-- Geometric side conditions; ask any finite set of clearance constraints. -/
structure Air (ι : Type) where
  shifts : Finset ((ι → ℝ) × ℝ)
  upper : ℝ
  pos : 0 < upper

variable {ι : Type}

structure Air.Clear (a : Air ι) (K : Set (ι → ℝ)) (y : ι → ℝ) (b w : ℝ) : Prop where
  y_mem : y ∈ K
  b_pos : 0 < b
  w_pos : 0 < w
  small : w < a.upper
  clear : ∀ r ∈ a.shifts, y + w • r.1 ∈ K ∧ 0 < b + w * r.2

/-- Parameters for relaxations of the stage price calls. -/
structure Slack (F : Type) where
  tint : F
  high : ℝ

variable {F S : Type} {α : Type*} [Lattice α]

def Slack.relax (t : Slack F) (D : F → (ι → ℝ) → ℝ → α)
    (s : F) (y : ι → ℝ) (h : ℝ) :=
  D t.tint y h ⊓ D s y t.high

def Stencil.cues [OrderBot α] [Zero F] (s : Stencil ι)
    (D : F → (ι → ℝ) → ℝ → α) (e : (S → ℝ) → F) (t : Slack F)
    (y : ι → ℝ) (b w : ℝ) : Cues S α where
  high q := t.relax D (e q) y (b+w)
  seek q a := D (e q) y (b+w*(a+s.step))
  given q a := s.neighbors.sup fun r =>
    t.relax D (e q) (y + w • r.1) (b+w*(a+r.2))
  base := D 0 y b


/-- Slot score embedding respecting words' charge multipliers. -/
structure Tuned [Fintype S] [Zero F] [Preorder F] (r : F → ℝ) (e : (S → ℝ) → F) : Prop where
  zero : e 0 = 0
  mono : Monotone e
  rate s : r (e s) = Crystal.Singer.decay s

end OAI.NumberTheory.Langlands.LatticeModifications.Chorale
