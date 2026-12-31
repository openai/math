module

public import Mathlib.SetTheory.Cardinal.Finite

/-! # Dimensions of jets -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

def gaugeDim (n : ℕ) (E : Type) : ℕ := n ^ 2 * Nat.card E

def jetDim (n : ℕ) (E : Type) (l : ℕ) : ℕ := l * gaugeDim n E

@[simp] lemma jetDim_zero (n : ℕ) (E : Type) : jetDim n E 0 = 0 := Nat.zero_mul _

lemma jetDim_succ (n : ℕ) (E : Type) (l : ℕ) :
    jetDim n E (l+1) = jetDim n E l + gaugeDim n E := Nat.succ_mul _ _

end OAI.NumberTheory.Langlands.LatticeModifications
