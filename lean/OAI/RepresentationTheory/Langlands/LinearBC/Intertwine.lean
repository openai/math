module

public import OAI.RepresentationTheory.Langlands.LinearBC.Linear
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Intertwiners and scalar extension

Purely linear version, used for both group representations and
Weil–Deligne pairs. For finite-dimensional domain the extended
intertwiners are spanned by the extensions of intertwiners. Over
infinite fields, this implies reflection of existence of injective
or bijective intertwiners: replace the coefficients one at a time,
avoiding a finite set where injectivity might be lost.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.RepresentationTheory.Langlands.LinearBC

open Module TensorProduct Function

variable {k l : Type} [Field k] [Field l] [Algebra k l]
  {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
  {ι : Type*} (A : ι → End k V) (B : ι → End k W)

section Slice

noncomputable section

/-- Projection on scalars. -/
def slice (π : l →ₗ[k] k) : l ⊗[k] W →ₗ[k] W :=
  (TensorProduct.lid k W).toLinearMap ∘ₗ π.rTensor W

theorem slice_tmul (π : l →ₗ[k] k) (c : l) (w : W) :
    slice π (c ⊗ₜ[k] w) = π c • w := rfl

theorem slice_natural (π : l →ₗ[k] k) (f : V →ₗ[k] W) (x : l ⊗[k] V) :
    slice π (f.baseChange l x) = f (slice π x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul => rw [LinearMap.baseChange_tmul, slice_tmul, slice_tmul, map_smul]

end

end Slice

variable [Module.Finite k V]

theorem exists_sum_intertwining
    (f : (l ⊗[k] V) →ₗ[l] (l ⊗[k] W))
    (hf : ∀ i, f ∘ₗ (A i).baseChange l = (B i).baseChange l ∘ₗ f) :
    ∃ (J : Type) (s : Finset J) (b : J → l) (g : J → V →ₗ[k] W),
      (∀ j i, g j ∘ₗ A i = B i ∘ₗ g j) ∧
      f = ∑ j ∈ s, b j • (g j).baseChange l := by
  classical
  let b := Module.Free.chooseBasis k l
  obtain ⟨g, hg⟩ := eq_repr_basis_left b ((homEquiv k l V W).symm f)
  have he : f = ∑ j ∈ g.support, b j • (g j).baseChange l := by
    simpa only [Finsupp.sum, map_sum, homEquiv_tmul, LinearEquiv.apply_symm_apply]
      using congrArg (homEquiv k l V W) hg.symm
  refine ⟨_, g.support, b, g, ?_, he⟩
  intro j i
  have coeff (x : V) : slice (b.coord j) (f (1 ⊗ₜ[k] x)) = g j x := by
    simp only [he, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
      smul_tmul', smul_eq_mul, mul_one, map_sum, slice_tmul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ h; simp [h]
    · intro h; simp [Finsupp.notMem_support_iff.mp h]
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← coeff, ← coeff,
    ← slice_natural, ← LinearMap.baseChange_tmul, ← LinearMap.comp_apply, hf]
  rfl

private theorem exists_perturb (f g : V →ₗ[k] W) (hf : Injective f)
    (S : Set k) (hS : S.Infinite) :
    ∃ t ∈ S, Injective ⇑(f + t • g) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨t, ht, hn⟩ := hS.exists_notMem_finite <|
    (End.finite_hasEigenvalue (r ∘ₗ g)).image (fun a => -a⁻¹)
  refine ⟨t, ht, ?_⟩
  by_cases ht0 : t = 0
  · simpa only [ht0, zero_smul, add_zero]
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra h
  apply hn
  refine ⟨-t⁻¹, End.hasEigenvalue_of_hasEigenvector (x := x) ?_, by simp⟩
  rw [End.hasEigenvector_iff, End.mem_eigenspace_iff]
  refine ⟨?_, h⟩
  have e : x + t • r (g x) = 0 := by
    have h' := congrArg r hx
    rw [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      ← LinearMap.comp_apply, hr, map_zero] at h'
    exact h'
  have e' : t • r (g x) = -x := eq_neg_of_add_eq_zero_right e
  rw [LinearMap.comp_apply, neg_smul, ← smul_neg, ← e', inv_smul_smul₀ ht0]

variable [Infinite k]

/-- Reflection of existence of injective intertwiners. -/
theorem exists_injective_of_baseChange
    (f : (l ⊗[k] V) →ₗ[l] (l ⊗[k] W))
    (hf : ∀ i, f ∘ₗ (A i).baseChange l = (B i).baseChange l ∘ₗ f)
    (hinj : Injective f) :
    ∃ u : V →ₗ[k] W, (∀ i, u ∘ₗ A i = B i ∘ₗ u) ∧ Injective u := by
  classical
  obtain ⟨J, s, b, g, hg, he⟩ := exists_sum_intertwining A B f hf
  suffices ∀ (z : V →ₗ[k] W), (∀ i, z ∘ₗ A i = B i ∘ₗ z) →
      Injective ⇑(z.baseChange l + ∑ j ∈ s, b j • (g j).baseChange l) →
      ∃ u : V →ₗ[k] W, (∀ i, u ∘ₗ A i = B i ∘ₗ u) ∧ Injective u from
    this 0 (by simp) (by simpa [← he])
  clear hf hinj he f
  induction s using Finset.induction_on with
  | empty =>
    intro z hz hinj
    refine ⟨z, hz, (Module.FaithfullyFlat.lTensor_injective_iff_injective k l z).mp ?_⟩
    rw [Finset.sum_empty, add_zero] at hinj
    exact hinj
  | @insert j s hj ih =>
    intro z hz hinj
    rw [Finset.sum_insert hj] at hinj
    have hi : Injective (fun a => algebraMap k l a - b j) :=
      fun _ _ h => (algebraMap k l).injective (sub_left_inj.mp h)
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_perturb _ ((g j).baseChange l)
      hinj _ (Set.infinite_range_of_injective hi)
    refine ih (z + a • g j) (fun i => ?_) ?_
    · rw [LinearMap.add_comp, LinearMap.smul_comp, hz, hg,
        LinearMap.comp_add, LinearMap.comp_smul]
    · rw [LinearMap.baseChange_add, LinearMap.baseChange_smul, ← algebraMap_smul l]
      rw [add_assoc, add_right_comm (b j • _), ← add_smul, add_sub_cancel, ← add_assoc] at ha
      exact ha

/-- Reflection of existence of intertwining equivalences. -/
theorem exists_equiv_of_baseChange [Module.Finite k W]
    (f : (l ⊗[k] V) ≃ₗ[l] (l ⊗[k] W))
    (hf : ∀ i, f ∘ₗ (A i).baseChange l = (B i).baseChange l ∘ₗ f) :
    ∃ e : V ≃ₗ[k] W, ∀ i, e ∘ₗ A i = B i ∘ₗ e := by
  obtain ⟨u, hu, hinj⟩ := exists_injective_of_baseChange A B _ hf f.injective
  have hr : finrank k V = finrank k W := by
    simpa only [finrank_baseChange] using f.finrank_eq
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq u hinj hr, hu⟩

end OAI.RepresentationTheory.Langlands.LinearBC
