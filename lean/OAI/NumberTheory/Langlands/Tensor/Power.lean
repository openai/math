module

public import OAI.NumberTheory.Langlands.Tensor.Format
public import Mathlib.Algebra.BigOperators.Finprod

/-! # Forming tensor products -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X α β K : Type}

/-- Tensor product of two arrays. -/
def outer [Mul K] (t : α → K) (u : β → K) (a : α × β) : K := t a.1 * u a.2

/-- Tensor product of a family. -/
def tpi [CommMonoid K] {ι : Type} {α : ι → Type}
    (t : ∀ i, α i → K) (a : ∀ i, α i) : K :=
  ∏ᶠ i, t i (a i)

/-- Tensor power indexed by `Fin n`. -/
def tpow [CommMonoid K] (t : α → K) (n : ℕ) : (Fin n → α) → K :=
  tpi (fun _ => t)

/-- Tensor power of the format. -/
def Format.pow (A : Format X α) (n : ℕ) : Format X (Fin n → α) :=
  Format.pi (fun _ => A)

@[simp]
theorem Format.pow_eqAt (A : Format X α) (n : ℕ) (x a b) :
    (A.pow n).eqAt x a b ↔ ∀ i, A.eqAt x (a i) (b i) := Iff.rfl

end OAI.NumberTheory.Langlands.Tensor
