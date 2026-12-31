module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fintype.Order

/-!
# Triangular changes

An elementary observation for implementing shears (Paper 4, `rates:coarse`).
Used to justify invertibility of the associated changes on each of several
objects — the sample itself, the digit, the lattice of periods.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer


open Function

variable {ρ : Type} {X : ρ → Type} (l : ρ → ℕ)

/-- A triangular family of permutations is invertible. -/
lemma triangular_perm [Finite ρ] (P : (i : ρ) → (∀ i, X i) → Equiv.Perm (X i))
    (hP : ∀ i (x y : ∀ i, X i), (∀ j, l j < l i → x j = y j) → P i x = P i y) :
    Bijective (fun x i => P i x (x i)) := by
  constructor
  · intro x y h
    funext i
    induction i using (measure l).wf.induction with
    | h i ih =>
      have : P i x (x i) = P i y (y i) := congrFun h i
      rw [hP i x y ih] at this
      exact (P i y).injective this
  · intro y
    suffices h : ∀ n, ∃ x, ∀ i, l i < n → P i x (x i) = y i by
      let := Fintype.ofFinite ρ
      obtain ⟨x,hx⟩ := h ((Finset.univ.sup l)+1)
      exact ⟨x, funext fun i => hx i (Nat.lt_add_one_of_le
        (Finset.le_sup (f := l) (Finset.mem_univ i)))⟩
    intro n
    induction n with
    | zero => exact ⟨y, fun i hi => by omega⟩
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih
      refine ⟨fun i => (P i x).symm (y i), fun i hi => ?_⟩
      rw [hP i _ x fun j hj => (P j x).symm_apply_eq.mpr (hx j (by omega)).symm]
      exact (P i x).apply_symm_apply _

lemma triangular_add [Finite ρ] [∀ i, AddGroup (X i)]
    (F : (∀ i, X i) → ∀ i, X i)
    (hF : ∀ i x y, (∀ j, l j < l i → x j = y j) → -x i + F x i = -y i + F y i) :
    Bijective F := by
  simpa using triangular_perm l (fun i x => Equiv.addRight (-x i + F x i))
    (fun i x y h => congrArg _ (hF i x y h))

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer
