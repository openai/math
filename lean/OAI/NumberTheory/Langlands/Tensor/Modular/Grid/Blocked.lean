module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Grid.Defs

/-!
# Blocked modular comparison

P1 definition tensor:blocked.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Modular.Grid

variable {K : Type} [Field K]

/-- Way of forming blocks and numbering copies within each. -/
structure Batch (n : ℕ) where
  J : Type
  [fin : Fintype J]
  size : J → ℕ
  pos : ∀ j, 0 < size j
  pack : (Σ j, Fin (size j)) ≃ Fin n

attribute [instance] Batch.fin

variable {n : ℕ} {X α β : Type}

/-- The partition into color classes has part sizes ≤ b. -/
def Fine (χ : Fin n → Fin n) (b : ℕ) : Prop :=
  ∀ c, Nat.card {i // χ i = c} ≤ b

namespace Batch

def Coarser (p : Batch n) (χ : Fin n → Fin n) : Prop :=
  ∀ i j, χ i = χ j → (p.pack.symm i).1 = (p.pack.symm j).1

def slice (p : Batch n) (a : Fin n → α) (j : p.J) : Fin (p.size j) → α :=
  fun i => a (p.pack ⟨j, i⟩)

end Batch

/-- A finite list (presented separately per block size) of permitted
block gates, over the ring of integers. -/
structure Library (K : Type) [Field K] (A : Format X α) (B : Format X β) where
  cap : ℕ
  permits (m : ℕ) : Set (Gates (B.pow m) (A.pow m) K)
  finite : ∀ m, (permits m).Finite
  integral : ∀ m, ∀ g ∈ permits m, ∀ x a b, IsIntegral ℤ (g x a b)

/- Only `m ≤ cap` are relevant. -/

variable {A : Format X α} {B : Format X β}

/-- The palette of terms, before multiplying by a scalar. Each uses
its own choice of blocks coarsening the input partition. -/
def Library.palette (L : Library K A B) (u : β → K) (χ : Fin n → Fin n) :
    Set ((Fin n → α) → K) :=
  {v | ∃ (p : Batch n) (g : ∀ j, Gates (B.pow (p.size j)) (A.pow (p.size j)) K),
    p.Coarser χ ∧ (∀ j, p.size j ≤ L.cap) ∧ (∀ j, g j ∈ L.permits _) ∧
    ∀ a, v a = ∏ j, (g j).apply (tpow u _) (p.slice a j)}

/-- Blocked comparison. For every accuracy rate c, overhead rate ε
(both in bits) and initial block bound b, the following holds for all
large n and every input partition of n copies into parts of size ≤ b.
The power of t can be made using this palette (from copies of u),
scalar multipliers and errors; scalar bit rate and library uniform
in n and partition. -/
def Blocked (A : Format X α) (t : α → K) (B : Format X β) (u : β → K) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ b : ℕ,
    ∃ (r : ℝ) (L : Library K A B), 0 < r ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ χ, Fine χ b →
        Make (L.palette u χ) (tpow t n) (r*n) (ε*n) (-c*n)

end OAI.NumberTheory.Langlands.Tensor.Modular.Grid
