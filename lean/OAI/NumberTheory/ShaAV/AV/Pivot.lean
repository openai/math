module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Choosing pivots for Galois descent

The coordinates of the row-reduced basis of an invariant subspace are
themselves invariant. We use this observation with finite-dimensional spaces
of polynomials, where the coordinates are coefficients and invariance is
under all ambient-field automorphisms fixing the data.
-/

@[expose] public section
noncomputable section

namespace SAV
open Module

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Some selection of coordinates identifies the space with a tuple space. -/
theorem exists_pivots (coord : ι → Dual k V)
    (hc : ∀ v, (∀ i, coord i v = 0) → v = 0) :
    ∃ (pivot : Fin (finrank k V) → ι) (e : V ≃ₗ[k] Fin (finrank k V) → k),
      ∀ v i, e v i = coord (pivot i) v := by
  have h : Submodule.span k (Set.range coord) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    by_contra! he
    exact hz (hc z (fun i => he _ (Set.mem_range_self i)))
  -- As in SF.exists_basis_subset.
  let b₀ := Basis.ofSpan h.ge
  let b := b₀.reindex (b₀.indexEquiv (finBasis k V).dualBasis)
  have hb (i) : ∃ j, coord j = b i := by
    dsimp only [b]
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset h.ge (Set.mem_range_self _)
  choose p hp using hb
  refine ⟨p, (evalEquiv k V).trans b.dualBasis.equivFun, fun v i => ?_⟩
  rw [LinearEquiv.trans_apply, Basis.dualBasis_equivFun, hp]
  rfl

/-- One basis is invariant under every coordinatewise field automorphism
preserving the space. -/
theorem exists_fixed_basis (coord : ι → Dual k V)
    (hc : ∀ v, (∀ i, coord i v = 0) → v = 0) :
    ∃ b : Basis (Fin (finrank k V)) k V, ∀ (g : k ≃+* k),
      (∀ v, ∃ w, ∀ i, coord i w = g (coord i v)) →
      ∀ j i, g (coord i (b j)) = coord i (b j) := by
  obtain ⟨p,e,he⟩ := exists_pivots coord hc
  let b := Basis.ofEquivFun e
  refine ⟨b, fun g hg j i => ?_⟩
  obtain ⟨w,hw⟩ := hg (b j)
  suffices w = b j from (hw i).symm.trans (congrArg (coord i) this)
  apply e.injective
  funext m
  rw [he w, hw, ← he]
  have : e = b.equivFun := by simp [b]
  rw [this, Basis.equivFun_self]
  split <;> simp

end SAV
