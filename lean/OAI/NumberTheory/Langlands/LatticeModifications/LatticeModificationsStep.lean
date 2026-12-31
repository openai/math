module

public import Mathlib.Data.Finset.Card

/-!
# Common indices of lattice modifications

Used by Paper 4 (e.g. lists of steps, fixed chains)
and Paper 5 (e.g. words).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

/-- Index of an elementary modification of rank `1` through `n`.
Words are represented by `List (Step n Emb)`. -/
@[ext]
structure Step (n : ℕ) (Emb : Type) where
  /-- Factor in which the modification is made. -/
  factor : Emb
  /-- `true` for a downward step (sublattice), `false` for upward. -/
  down : Bool
  rank : ℕ
  rank_pos : 0 < rank
  rank_le : rank ≤ n
deriving DecidableEq

namespace Step

variable {n : ℕ} {Emb Emb' : Type}

/-- Reverse the direction. -/
def rev (s : Step n Emb) : Step n Emb :=
  { s with down := !s.down }

/-- Relabel factors. -/
def map (f : Emb → Emb') (s : Step n Emb) : Step n Emb' :=
  { s with factor := f s.factor }

/-- Grassmannian dimension. -/
def dim (s : Step n Emb) : ℕ :=
  s.rank * (n - s.rank)

/-- Charge (positive upwards). -/
def charge (s : Step n Emb) : ℤ :=
  if s.down then -(s.rank : ℤ) else s.rank

/-- Subset indexing a coordinate fixed point or exterior tensor basis element. -/
abbrev Idx (s : Step n Emb) :=
  {I : Finset (Fin n) // I.card = s.rank}

/-- Fixed chain indices for a word. -/
abbrev Idxs (A : List (Step n Emb)) :=
  ∀ i : Fin A.length, (A.get i).Idx

variable (s : Step n Emb) (f : Emb → Emb')

@[simp] lemma rev_factor : s.rev.factor = s.factor := rfl
@[simp] lemma rev_down : s.rev.down = !s.down := rfl
@[simp] lemma rev_rank : s.rev.rank = s.rank := rfl
@[simp] lemma rev_dim : s.rev.dim = s.dim := rfl
@[simp] lemma rev_charge : s.rev.charge = -s.charge := by
  cases hd : s.down <;> simp [charge, hd]

@[simp] lemma rev_rev : s.rev.rev = s := by ext <;> simp

@[simp] lemma map_factor : (s.map f).factor = f s.factor := rfl
@[simp] lemma map_down : (s.map f).down = s.down := rfl
@[simp] lemma map_rank : (s.map f).rank = s.rank := rfl
@[simp] lemma map_dim : (s.map f).dim = s.dim := rfl
@[simp] lemma map_charge : (s.map f).charge = s.charge := rfl
lemma map_rev : s.rev.map f = (s.map f).rev := rfl

end Step

end OAI.NumberTheory.Langlands.LatticeModifications
