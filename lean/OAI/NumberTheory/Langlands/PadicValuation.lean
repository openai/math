module

public import OAI.NumberTheory.Langlands.QpBar
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import Mathlib.Analysis.Normed.Field.WithAbs
import OAI.NumberTheory.Langlands.LocalFieldBase
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Field.Instances

/-!
# Realization of a p-adic valuation via an embedding

We represent an extension of the p-adic valuation to an algebraic number field
(not necessarily finite) by its associated absolute value, normalized to give
the usual p-adic norm on the rationals.
-/

public section

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  {p : ℕ} [Fact p.Prime]

private theorem of_complete {C : Type} [NormedField C] [CompleteSpace C]
    (f : K →+* C) (h : ∀ n : ℕ, ‖f n‖ = ‖(n : ℚ_[p])‖) :
    ∃ τ : K →+* QpBar p, ∀ x : K, ‖τ x‖ = ‖f x‖ := by
  have : CharZero C := ⟨fun a b h ↦ Nat.cast_injective (R := K) (f.injective (by simpa))⟩
  simp only [map_natCast] at h
  obtain ⟨ι, hι⟩ := exists_primeBase_hom (Padic.denseRange_ratCast p) h
  let := ι.toAlgebra
  have : NormSMulClass ℚ_[p] C :=
    normSMulClass_of_norm_algebraMap (hι.norm_map_of_map_zero (map_zero _))
  let A := algebraicClosure ℚ_[p] C
  have hf (x : K) : f x ∈ A := by
    have hx := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom f.toRatAlgHom
    exact mem_algebraicClosure_iff.mpr (hx.extendScalars (algebraMap ℚ ℚ_[p]).injective)

  have : Algebra.IsAlgebraic ℚ_[p] A := algebraicClosure.isAlgebraic ..
  let g : A →ₐ[ℚ_[p]] QpBar p := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (f.codRestrict A hf), fun x ↦
    (isometry_of_isAlgebraic g).norm_map_of_map_zero (map_zero g) (⟨_, hf x⟩ : A)⟩

open UniformSpace.Completion in
theorem exists_padic_embedding_of_absoluteValue (v : AbsoluteValue K ℝ)
    (h : ∀ x : ℚ, v x = ‖(x : ℚ_[p])‖) :
    ∃ τ : K →+* QpBar p, ∀ x : K, ‖τ x‖ = v x := by
  let f : K →+* v.Completion :=
    coeRingHom.comp (WithAbs.equiv v).symm.toRingHom
  have hf (x : K) : ‖f x‖ = v x := norm_coe ((WithAbs.equiv v).symm x)
  obtain ⟨τ, hτ⟩ := of_complete f (p := p) (fun n ↦ (hf n).trans (by simpa using h n))
  exact ⟨τ, fun x ↦ (hτ x).trans (hf x)⟩

end OAI.NumberTheory.Langlands
