module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Splitting a function into pure tensors
-/

@[expose] public section

noncomputable section
open Module

namespace SAV

variable {K X Y : Type*} [Field K]

/-- A family in a finite-dimensional function space. If every value belongs
to some linear space of functions on the indexing type, so do all the
coefficients (and indeed all linear functionals). -/
lemma dual_mem_of_values
    (V : Submodule K (X → K)) (W : Submodule K (Y → K))
    [Module.Finite K V]
    (f : Y → V)
    (h : ∀ x, (fun y => (f y).1 x) ∈ W)
    (φ : Dual K V) :
    (fun y => φ (f y)) ∈ W := by
  let ev (x : X) : V →ₗ[K] K := (LinearMap.proj x).comp V.subtype
  have hs : Submodule.span K (Set.range ev) = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero (fun z hz => ?_)
    by_contra! h'
    exact hz <| Subtype.ext <| funext fun x => h' (ev x) ⟨x,rfl⟩
  let fA : (V →ₗ[K] K) →ₗ[K] (Y → K) := {
    toFun := fun ψ y => ψ (f y)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hi : ⊤ ≤ W.comap fA := by
    rw [←hs, Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    exact h x
  exact hi (show φ ∈ (⊤ : Submodule K (V →ₗ[K] K)) from Submodule.mem_top)


/-- Separate membership in spaces of functions implies membership in the
span of products, if one space is finite-dimensional. -/
lemma mem_span_mul_separate
    (V : Submodule K (X → K)) (W : Submodule K (Y → K))
    [Module.Finite K V]
    (f : X × Y → K)
    (hf : ∀ y, (fun x => f (x,y)) ∈ V)
    (hg : ∀ x, (fun y => f (x,y)) ∈ W) :
    f ∈ Submodule.span K {p | ∃ s ∈ V, ∃ t ∈ W,
      p = fun z : X × Y => s z.1 * t z.2} := by
  let g : Y → V := fun y => ⟨fun x => f (x,y), hf y⟩
  let b := Module.finBasis K V
  have e : f = ∑ i, fun z => (b.coord i) (g z.2) * (b i).1 z.1 := by
    funext ⟨x,y⟩
    have := congrArg (fun a : V => a.1 x) (b.sum_repr (g y))
    simpa only [Submodule.coe_sum, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply] using! this.symm
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span
    ⟨(b i).1, (b i).2, _, dual_mem_of_values V W g hg (b.coord i), funext fun _ => mul_comm _ _⟩

end SAV
