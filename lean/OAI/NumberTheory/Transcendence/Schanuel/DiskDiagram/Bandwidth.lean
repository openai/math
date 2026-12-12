module

public import OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Calibration
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Digits

/-!
Digit band as calibrated reference wire.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram

open Filter Growth
open scoped Alphabet

variable {ι J : Type}

/-- Digit counts define narrow wires on this venue. -/
def Bandwidth (R : DiagramScale ι J) (b : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in R.U, R.weight i * b (R.k i) ≤ C

namespace Bandwidth

variable {R : DiagramScale ι J} {a b : ℕ → ℕ}

theorem mono (h : Bandwidth R b) (h' : ∀ᶠ i in R.U, a (R.k i) ≤ b (R.k i)) : Bandwidth R a :=
  h.imp fun _ h => (h.and h').mono fun _ hi =>
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi.2) (R.nonneg _)).trans hi.1

abbrev wire (h : Bandwidth R b) (α : Type) [Finite α] : Wire R where
  carrier k := ComplexDigits (b k) α
  narrow := by
    obtain ⟨C,hC⟩ := h
    refine ⟨Nat.card α * (2 * C * Real.log 2), hC.mono fun i hi => ?_⟩
    rw [ComplexDigits.width_eq, mul_left_comm, ← mul_assoc _ _ (Real.log _), mul_left_comm _ 2]
    gcongr

end Bandwidth
end OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram
