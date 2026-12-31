module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Weighted permutations

Combinatorial description of cyclic normal forms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

/-- A permutation with integer weights on the arrows.
For the action on column vectors, the arrow of weight `weight i`
is thought of as going from `perm i` to `i`. -/
@[ext]
structure Weighted (I : Type) where
  perm : Equiv.Perm I
  weight : I → ℤ

namespace Weighted

variable {I : Type}

instance : One (Weighted I) := ⟨⟨1, 0⟩⟩

@[simp] lemma one_perm : (1 : Weighted I).perm = 1 := rfl
@[simp] lemma one_weight : (1 : Weighted I).weight = 0 := rfl

variable (M : Weighted I)

/-- Net weight following `j` arrows backwards. -/
def cost (j : ℕ) (i : I) : ℤ :=
  ∑ b ∈ Finset.range j, M.weight ((M.perm ^ b) i)

/-- Period. -/
abbrev period (i : I) := Function.minimalPeriod M.perm i

/-- Average weight around a cycle. -/
def slope (i : I) : ℚ :=
  (M.cost (M.period i) i : ℚ) / (M.period i : ℚ)

/-- Blocks in reduced (Dieudonné–Manin) form. In each cycle all weights are zero except
possibly one, which is prime to the length. In particular a zero-weight block must
have length one. -/
def Reduced : Prop :=
  ∀ i : I, ∃ a < M.period i, ∃ r : ℤ,
    (M.period i).Coprime r.natAbs ∧
    ∀ b < M.period i, M.weight ((M.perm ^ b) i) = if b = a then r else 0

end Weighted
end OAI.NumberTheory.Langlands.LatticeModifications
