module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsStep
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Sum

/-!
# Shape of a string

Paper 4. Combinatorial shape for **one slot**.
There is a word of legs from `FX` to `X`, and also internal-state-free
auxiliary projective factors. We treat each latter panel by the same
rank-one-down modification mechanism, on a new set of factors.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

@[ext]
structure Profile (n : ℕ) (E : Type) where
  word : List (Step n E)
  /-- Number of auxiliary panels. -/
  m : ℕ
  /-- Dimension of auxiliary projective factor. -/
  dim : Fin m → ℕ

namespace Profile

variable {n : ℕ} {E : Type} (P : Profile n E)

abbrev Leg := Fin P.word.length

/-- Bounds a pair of successive lattices (at `castSucc`, `succ`) per leg. -/
abbrev Vertex := Fin (P.word.length + 1)

abbrev Aux := Fin P.m
abbrev Panel := P.Leg ⊕ P.Aux

/-- Rank of lattice being modified. -/
abbrev size : P.Panel → ℕ
  | .inl _ => n
  | .inr i => P.dim i + 1

/-- Index set of factors of the lattice being modified. -/
abbrev Factors : P.Panel → Type
  | .inl _ => E
  | .inr _ => Unit

instance [Fintype E] : ∀ i, Fintype (P.Factors i)
  | .inl _ => inferInstanceAs (Fintype E)
  | .inr _ => inferInstanceAs (Fintype Unit)

instance [DecidableEq E] : ∀ i, DecidableEq (P.Factors i)
  | .inl _ => inferInstanceAs (DecidableEq E)
  | .inr _ => inferInstanceAs (DecidableEq Unit)

def step : (i : P.Panel) → Step (P.size i) (P.Factors i)
  | .inl i => P.word.get i
  | .inr i => (show Step (P.dim i + 1) Unit from
      ⟨(), true, 1, by decide, Nat.succ_pos _⟩)

def panelDim (i : P.Panel) : ℕ := (P.step i).dim

def totalDim : ℕ := ∑ i, P.panelDim i

@[simp] lemma panelDim_inl (i : P.Leg) : P.panelDim (.inl i) = (P.word.get i).dim := rfl

@[simp] lemma panelDim_inr (i : P.Aux) : P.panelDim (.inr i) = P.dim i := by
  change 1 * (P.dim i + 1 - 1) = _
  rw [Nat.add_sub_cancel, Nat.one_mul]

end Profile

end OAI.NumberTheory.Langlands.LatticeModifications
