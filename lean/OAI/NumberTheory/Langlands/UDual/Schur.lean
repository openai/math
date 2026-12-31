module

public import OAI.NumberTheory.Langlands.URep.URepBasic
public import OAI.NumberTheory.Langlands.CompactBasic
import OAI.Analysis.Langlands.Integral
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Schur orthogonality
-/

open scoped ComplexConjugate
open MeasureTheory

public section

namespace OAI.NumberTheory.Langlands.UDual

open Analysis.Langlands MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] (X : UDual G)

open Matrix
open scoped Frobenius

lemma dim_pos : 0 < X.dim := by
  simpa only [UDual.rep, URep.Class.rep, URep.dim_rep] using X.simple.dim_pos

lemma scalar_of_commute (A : Matrix (Fin X.dim) (Fin X.dim) ℂ)
    (h : ∀ g, A * X.ρ g = X.ρ g * A) : ∃ c : ℂ, A = c • 1 := by
  let e := toLpLinAlgEquiv (n := Fin X.dim) (R := ℂ) 2
  have hc := X.simple.exists_smul_of_commutes (e A) (fun g ↦ by
    change e A * e (X.ρ g) = e (X.ρ g) * e A
    rw [← map_mul, ← map_mul, h])
  obtain ⟨c, hc⟩ := hc
  exact ⟨c, e.injective (by rw [map_smul, map_one]; exact hc)⟩

variable (Y : UDual G)

private lemma zero_of_intertwine (n : X ≠ Y) (A : Matrix (Fin X.dim) (Fin Y.dim) ℂ)
    (h : ∀ g, A * Y.ρ g = X.ρ g * A) : A = 0 := by
  let F : Y.rep.Hom X.rep := ⟨toLpLin 2 2 A, fun g ↦ by
    change toLpLin 2 2 A ∘ₗ toLpLin 2 2 (Y.ρ g) = toLpLin 2 2 (X.ρ g) ∘ₗ _
    rw [← toLpLin_mul, ← toLpLin_mul, h]⟩
  have hf := Y.simple.hom_eq_zero X.simple (mt (Y.iso_iff X).mp n.symm) F
  apply (toLpLin 2 2).injective
  rw [map_zero]
  exact congrArg (fun f : Y.rep.Hom X.rep ↦ f.toLinearMap) hf

variable [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

private lemma integrable_ρ_mul (A : Matrix (Fin X.dim) (Fin Y.dim) ℂ) :
    Integrable (fun g ↦ X.ρ g * A * Y.ρ g⁻¹) (haarProb G) :=
  ((X.urep.continuous_ρ.matrix_mul continuous_const).matrix_mul
    (Y.urep.continuous_ρ.comp continuous_inv)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private noncomputable def avg (A : Matrix (Fin X.dim) (Fin Y.dim) ℂ) :=
  ∫ g, X.ρ g * A * Y.ρ g⁻¹ ∂haarProb G

private lemma avg_intertwine (A : Matrix (Fin X.dim) (Fin Y.dim) ℂ) (g : G) :
    avg X Y A * Y.ρ g = X.ρ g * avg X Y A := by
  rw [avg, ← integral_matrix_mul_right (integrable_ρ_mul ..),
    ← integral_matrix_mul_left (integrable_ρ_mul ..), ← integral_mul_left_eq_self _ g]
  simp only [Matrix.mul_assoc, ← map_mul (Y.ρ), _root_.mul_inv_rev, inv_mul_cancel_right,
    map_mul (X.ρ)]

private lemma avg_self (A : Matrix (Fin X.dim) (Fin X.dim) ℂ) :
    avg X X A = (trace A / X.dim) • 1 := by
  obtain ⟨c, hc⟩ := X.scalar_of_commute _ (avg_intertwine X X A)
  have ht (g : G) : trace (X.ρ g * A * X.ρ g⁻¹) = trace A := by
    rw [trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have e := congrArg trace hc
  rw [avg, ← integral_matrix_trace (integrable_ρ_mul ..)] at e
  simp [ht] at e
  rw [hc, e, mul_div_cancel_right₀]
  exact_mod_cast X.dim_pos.ne'

lemma integral_ρ_conj (g : G) (i j : Fin X.dim) :
    ∫ h, X.ρ (h * g * h⁻¹) i j ∂haarProb G =
      if i = j then X.char g / X.dim else 0 := by
  simp only [map_mul]
  rw [integral_matrix_entry (integrable_ρ_mul ..), ← avg, avg_self]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero]; rfl

private lemma schur_avg (i j : Fin X.dim) (k l : Fin Y.dim) :
    ∫ g, X.ρ g i j * conj (Y.ρ g k l) ∂haarProb G =
      avg X Y (single j l 1) i k := by
  rw [avg, ← integral_matrix_entry (integrable_ρ_mul ..)]
  have hy g : Y.ρ g⁻¹ = (Y.ρ g)ᴴ := Y.urep.ρ_inv g
  simp [mul_apply, single, hy, ite_and]

lemma schur (i j k l : Fin X.dim) :
    ∫ g, X.ρ g i j * conj (X.ρ g k l) ∂haarProb G =
      if i = k ∧ j = l then (X.dim : ℂ)⁻¹ else 0 := by
  rw [schur_avg, avg_self]
  by_cases hik : i = k <;> by_cases hjl : j = l <;>
    simp [hik, hjl, trace, single]
  exact Or.inl (Ne.symm hjl)

lemma schur_ne (Y : UDual G) (h : X ≠ Y) (i j : Fin X.dim) (k l : Fin Y.dim) :
    ∫ g, X.ρ g i j * conj (Y.ρ g k l) ∂haarProb G = 0 := by
  rw [schur_avg, zero_of_intertwine X Y h _ (avg_intertwine X Y _)]
  rfl

lemma char_orthonormal (Y : UDual G) [Decidable (X = Y)] :
    ∫ g, X.char g * conj (Y.char g) ∂haarProb G = if X = Y then 1 else 0 := by
  change ∫ g, (∑ i, X.ρ g i i) * conj (∑ j, Y.ρ g j j) ∂haarProb G = _
  have int i j : Integrable (fun g ↦ X.ρ g i i * conj (Y.ρ g j j)) (haarProb G) :=
    ((X.coeff i i).continuous.mul (Y.coeff j j).continuous.star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ int i j]
  simp_rw [integral_finsetSum _ (fun j _ ↦ int _ j)]
  split_ifs with h
  · subst Y
    have : (X.dim : ℂ) ≠ 0 := by exact_mod_cast X.dim_pos.ne'
    simp [schur, this]
  · simp [schur_ne X Y h]

end OAI.NumberTheory.Langlands.UDual
