module

public import OAI.NumberTheory.Langlands.PlacesCompletion
public import OAI.NumberTheory.Langlands.LocalFieldBase
public import Mathlib.NumberTheory.Padics.ProperSpace

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Completions as local fields
-/

@[expose] public section

noncomputable section

open NumberField
open scoped TensorProduct

namespace OAI.NumberTheory.Langlands

open Langlands

variable {K : Type} [Field K] [NumberField K]

private theorem comp_finite (v : Place K)
    (k : Type) [NontriviallyNormedField k] [CompleteSpace k] [CharZero k]
    [NormedAlgebra k v.Comp] : FiniteDimensional k v.Comp := by
  let f := Algebra.TensorProduct.lift
    (Algebra.algHom k k v.Comp) (Algebra.algHom ℚ K v.Comp)
    (fun _ _ => mul_comm ..)
  have hf : DenseRange f :=
    v.denseRange.mono (by
      rintro _ ⟨x, rfl⟩
      exact ⟨1 ⊗ₜ[ℚ] x, by simp [f, Algebra.algHom]⟩)
  apply Module.Finite.of_surjective f.toLinearMap
  rw [← Set.range_eq_univ, ← LinearMap.coe_range,
    ← f.toLinearMap.range.closed_of_finiteDimensional.closure_eq]
  exact hf.closure_range

section

variable (v : InfinitePlace K)

instance : IsArch v.toPlace.Comp where
  norm_nat n := by
    rw [← map_natCast (algebraMap K v.toPlace.Comp), Place.norm_algebraMap, Place.abv_infinite,
      v.map_natCast]

instance : NormedAlgebra ℝ v.toPlace.Comp :=
  letI := (realHom v.Comp).toAlgebra
  haveI : NormSMulClass ℝ v.toPlace.Comp :=
    normSMulClass_of_norm_algebraMap ((isometry_realHom _).norm_map_of_map_zero (map_zero _))
  toNormedAlgebra ℝ _

instance : FiniteDimensional ℝ v.toPlace.Comp :=
  comp_finite v.toPlace ℝ

end

section

variable (v : FinPlace K)

theorem FinPlace.norm_p : ‖(v.p.val : v.Comp)‖ = (v.p.val : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap K v.Comp), Place.norm_algebraMap, v.abv_p]

instance : IsUltrametricDist v.toPlace.Comp := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one
  intro n
  rw [← map_natCast (algebraMap K v.Comp), Place.norm_algebraMap]
  simpa using v.abv_int_le_one (n : 𝓞 K)

instance : Fact v.p.val.Prime := ⟨v.p.property⟩

instance : Fact (v.p.val = v.p.val) := ⟨rfl⟩

variable (p : ℕ) [Fact p.Prime] [h : Fact (v.p.val = p)]

instance : NormedAlgebra ℚ_[p] v.toPlace.Comp :=
  have hp : ‖(p : v.Comp)‖ = (p : ℝ)⁻¹ := h.out ▸ v.norm_p
  letI := (padicHom v.Comp hp).toAlgebra
  haveI : NormSMulClass ℚ_[p] v.toPlace.Comp :=
    normSMulClass_of_norm_algebraMap
      ((isometry_padicHom _ hp).norm_map_of_map_zero (map_zero _))
  toNormedAlgebra ℚ_[p] _

instance : FiniteDimensional ℚ_[p] v.toPlace.Comp :=
  comp_finite v.toPlace ℚ_[p]

end

instance (v : Place K) : LocalFld v.Comp := by
  cases v with
  | finite v =>
    let := FiniteDimensional.proper ℚ_[v.p.val] v.Comp
    exact { normalized := Or.inr ⟨inferInstance, v.p, v.norm_p⟩ }
  | infinite v =>
    exact { normalized := Or.inl inferInstance }

end OAI.NumberTheory.Langlands
