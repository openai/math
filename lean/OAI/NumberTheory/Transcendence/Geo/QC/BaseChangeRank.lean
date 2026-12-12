module

public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChange
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension tests for scalar extension

Two more lemmas in the interface of `BaseChange`, used e.g. in paper 1
(de Rham comparison).
-/

namespace OAI.NumberTheory.Transcendence.IsBC

section Rank
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
    [StrongRankCondition R] [StrongRankCondition S]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]

/-- Scalar extension doesn't change the rank of a free module. -/
public theorem finrank_eq [Module.Free R M] {σ : R →+* S} {f : M → N} (h : IsBC σ f) :
    Module.finrank S N = Module.finrank R M := by
  let := σ.toAlgebra
  obtain ⟨e, _⟩ := h.exists_equiv rfl
  rw [← e.finrank_eq, Module.finrank_baseChange]

end Rank

variable {K k : Type*} [Field K] [Field k]
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module K M] [Module k N]

/-- Scalar extension of vector spaces, tested by spanning and a dimension inequality. -/
public theorem of_span_of_finrank_le [Module.Finite K M]
    {σ : K →+* k} (f : M →ₛₗ[σ] N)
    (span : Submodule.span k (Set.range f) = ⊤)
    (le : Module.finrank K M ≤ Module.finrank k N) :
    IsBC σ f := by
  let := σ.toAlgebra
  have bc := IsBC.tensor K k M
  apply (bc.iff_lift_bijective f).mpr
  have hr : (bc.lift f).range = ⊤ := by
    apply top_unique
    rw [← span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨_, bc.lift_apply f x⟩
  refine ⟨LinearMap.ker_eq_bot.mp ?_, LinearMap.range_eq_top.mp hr⟩
  have : Module.Finite k (TensorProduct K k M) := Module.Finite.of_basis ((Module.Free.chooseBasis K M).baseChange k)
  have he := (bc.lift f).finrank_range_add_finrank_ker
  rw [hr, finrank_top, bc.finrank_eq] at he
  exact Submodule.finrank_eq_zero.mp (by omega)

end OAI.NumberTheory.Transcendence.IsBC
