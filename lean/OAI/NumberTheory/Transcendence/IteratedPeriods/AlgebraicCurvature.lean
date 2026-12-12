module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Algebraic curvature of a connection matrix

The exterior derivative uses alternating tensors of Kähler differentials.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open TensorProduct KaehlerDifferential

variable {K A n : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype n]

def alternatingTensor (u v : Ω[A⁄K]) : Ω[A⁄K] ⊗[A] Ω[A⁄K] := u ⊗ₜ[A] v - v ⊗ₜ[A] u

variable (K A)

/-- Curvature dω + ω∧ω of d+ω vanishes. Here alternating tensors
realize the wedges (in characteristic zero, or invertible 2);
compute d(∑ a db) = ∑ da∧db, for all presentations of the entry. -/
structure ZeroCurvature (ω : Matrix n n Ω[A⁄K]) : Prop where
  display (i j : n) : ∃ l : List (A × A),
    (l.map fun p => p.1 • D K A p.2).sum = ω i j
  flat (i j : n) (l : List (A × A)) :
    (l.map fun p => p.1 • D K A p.2).sum = ω i j →
    (l.map fun p => alternatingTensor (D K A p.1) (D K A p.2)).sum +
      ∑ k, alternatingTensor (ω i k) (ω k j) = 0

end OAI.NumberTheory.Transcendence.IteratedPeriods
