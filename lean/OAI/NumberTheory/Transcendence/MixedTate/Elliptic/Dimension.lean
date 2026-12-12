module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.FD
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.NormTrace

/-!
# Linear dimension bound at fixed level

Quantitative variant of the norm argument for finite-dimensionality
in `Elliptic.FD`. Extract an independent subfamily of evaluations.
-/

open UpperHalfPlane ModularForm MatrixGroups Module

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] (k : ℤ)

private noncomputable def evPoint (z : ℍ) : Dual ℂ (ModularForm Γ k) where
  toFun f := f z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Γ.IsArithmetic]

private lemma dim_via_norm : finrank ℂ (ModularForm Γ k) ≤
    finrank ℂ (ModularForm 𝒮ℒ (k * Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ))) := by
  let ev := evPoint 𝒮ℒ (k * Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ))
  obtain ⟨ι, a, -, span, h⟩ := exists_linearIndependent' ℂ ev
  have := h.finite
  have := Fintype.ofFinite ι
  have hi : Function.Injective (LinearMap.pi fun i => evPoint Γ k (a i)) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    let g := ModularForm.norm 𝒮ℒ f
    suffices g = 0 by simpa [g, ModularForm.norm_eq_zero_iff]
    ext z
    have hmem : ev z ∈ Submodule.span ℂ (Set.range (ev ∘ a)) := by
      rw [span]
      exact Submodule.subset_span ⟨_, rfl⟩
    refine Submodule.span_induction (p := fun l _ => l g = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨i, rfl⟩
      have h : f (a i) = 0 := congrFun hf i
      change g (a i) = 0
      simpa [g, Finset.prod_eq_zero_iff, QuotientGroup.exists_mk] using ⟨1, by simpa⟩
    · rfl
    · intro _ _ _ _ h1 h2
      rw [LinearMap.add_apply, h1, h2, add_zero]
    · intro _ _ _ h1
      rw [LinearMap.smul_apply, h1, smul_zero]
  apply le_trans (LinearMap.finrank_le_finrank_of_injective hi)
  simpa using h.fintype_card_le_finrank

private lemma dim_one (n : ℕ) : finrank ℂ (ModularForm 𝒮ℒ n) ≤ n / 12 + 1 := by
  rcases Nat.even_or_odd n with h | h
  · have e := (finrank_eq_rank _ _).trans (dimension_level_one n h)
    rw [Nat.cast_inj.mp e]
    split <;> omega
  · have e := (finrank_eq_rank _ _).trans
      (levelOne_odd_weight_rank_zero (show Odd (n : ℤ) by exact_mod_cast h))
    rw [Nat.cast_eq_zero.mp e]
    exact Nat.zero_le _

public theorem dim_ModularForm :
    ∃ C : ℕ, ∀ n : ℕ, finrank ℂ (ModularForm Γ n) ≤ C * (n+1) := by
  let d := Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ)
  refine ⟨d + 1, fun n => (dim_via_norm Γ n).trans ?_⟩
  rw [← Nat.cast_mul]
  apply (dim_one (n*d)).trans
  rw [mul_comm, mul_add, add_mul]
  omega

public theorem dim_CuspForm :
    ∃ C : ℕ, ∀ n : ℕ, finrank ℂ (CuspForm Γ n) ≤ C * (n+1) := by
  obtain ⟨C, h⟩ := dim_ModularForm Γ
  refine ⟨C, fun n => le_trans ?_ (h n)⟩
  have := finiteDim_ModularForm Γ n
  exact LinearMap.finrank_le_finrank_of_injective CuspForm.toModularFormₗ_injective

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
