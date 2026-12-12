module

public import OAI.NumberTheory.Transcendence.Geo.Betti.UCT

/-! # Detection by a finite set of generators -/

public section

namespace OAI.NumberTheory.Transcendence.Betti.Frame

open Module

variable (F : Frame) {i : ℤ}

lemma pair_zero {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (p : A →+ B →+ C) (x : (F.cochain A).E i) (c : F.gen i →₀ B)
    (h : ∀ g ∈ c.support, F.eval x g = 0) : F.pair p x c = 0 := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun g hg => by rw [pair_single, h g hg, map_zero]; rfl

variable {k : Type} [Field k] [(F.cochain k).Scalar k] [F.Compatible k k]

/-- To detect if a cocycle represents the zero class in a given finite
subspace, it suffices to evaluate on finitely many generators. -/
lemma exists_detect
    {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (f : V →ₗ[k] (F.cochain k).H i) (hf : Function.Injective f) :
    ∃ s : Finset (F.gen i),
      ∀ (v : V) (x : (F.cochain k).E i), (F.cochain k).Cycle x →
        (F.cochain k).cl x = f v → (∀ g ∈ s, F.eval x g = 0) → v = 0 := by
  classical
  let b := finBasis k V
  choose c hc e using fun j => F.exists_cycleEval_on k f hf (b.coord j)
  refine ⟨Finset.univ.biUnion fun j => (c j).support, fun v x hx hcl h0 => ?_⟩
  apply b.repr.injective
  rw [map_zero]
  ext j
  change b.coord j v = 0
  rw [← e j, ← hcl, cycleEval_cl _ _ (hc j) hx]
  exact pair_zero _ _ _ _ fun g hg => h0 g (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hg⟩)

end OAI.NumberTheory.Transcendence.Betti.Frame
