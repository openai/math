module

public import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.NormTrace

/-!
# Finite dimensionality of modular form spaces

Evaluation at enough points is injective by taking the norm to level one.
-/

open UpperHalfPlane ModularForm MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] (k : ℤ)

noncomputable def sample (s : Finset ℍ) : ModularForm Γ k →ₗ[ℂ] (s → ℂ) where
  toFun f z := f z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sample_one : ∃ s : Finset ℍ,
    ∀ f : ModularForm 𝒮ℒ k, (∀ z ∈ s, f z = 0) → f = 0 := by
  classical
  let K (s : Finset ℍ) := LinearMap.ker (sample 𝒮ℒ k s)
  have mem (s : Finset ℍ) (f : ModularForm 𝒮ℒ k) : f ∈ K s ↔ ∀ z ∈ s, f z = 0 := by
    unfold K
    rw [LinearMap.mem_ker, funext_iff, Subtype.forall]
    rfl
  let d (s : Finset ℍ) := Module.finrank ℂ (K s)
  obtain ⟨s, hs⟩ := Nat.sInf_mem (Set.range_nonempty d)
  refine ⟨s, fun f hf => ?_⟩
  ext z
  have he : K (insert z s) = K s := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro g hg
      rw [mem] at hg ⊢
      exact fun v hv => hg v (Finset.mem_insert_of_mem hv)
    · change d s ≤ d _
      rw [hs]
      exact Nat.sInf_le (Set.mem_range_self _)
  have hh := (mem s f).mpr hf
  rw [← he, mem] at hh
  exact hh z (Finset.mem_insert_self ..)

public theorem finiteDim_ModularForm [Γ.IsArithmetic] :
    FiniteDimensional ℂ (ModularForm Γ k) := by
  obtain ⟨s, hs⟩ := sample_one (k * Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ))
  apply FiniteDimensional.of_injective (sample Γ k s)
  rw [injective_iff_map_eq_zero]
  intro f hf
  suffices ModularForm.norm 𝒮ℒ f = 0 by simpa [ModularForm.norm_eq_zero_iff]
  apply hs
  intro z hz
  -- Identity factor in norm product, as in Mathlib NormTrace.
  have h : f z = 0 := congrFun hf ⟨z, hz⟩
  simpa [Finset.prod_eq_zero_iff, QuotientGroup.exists_mk] using ⟨1, by simpa⟩

public theorem finiteDim_CuspForm [Γ.IsArithmetic] :
    FiniteDimensional ℂ (CuspForm Γ k) :=
  letI := finiteDim_ModularForm Γ k
  FiniteDimensional.of_injective CuspForm.toModularFormₗ CuspForm.toModularFormₗ_injective

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
