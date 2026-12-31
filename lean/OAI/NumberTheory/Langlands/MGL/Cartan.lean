module

public import OAI.NumberTheory.Langlands.MaxK
public import OAI.NumberTheory.Langlands.Uniformizer

import OAI.NumberTheory.Langlands.MGL.Elimination
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Nonarchimedean Cartan decomposition of GL

We prove existence of the decomposition `k diag(π ^ a) k'` with `a` dominant.
-/

public section

noncomputable section

open Matrix

namespace OAI.NumberTheory.Langlands.MGL

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Normalize a diagonal element modulo `maxK`, by powers of a uniformizer. -/
lemma diag_eq_pow_mul (d : Fin n → Kˣ) {π : Kˣ} (hπ : IsUnif (π : K)) :
    ∃ k : maxK n K, diag d = diag (fun i ↦ π ^ ordInt (d i : K)) * k.val := by
  let e := fun i ↦ π ^ ordInt (d i : K)
  have he : diag (e⁻¹ * d) ∈ maxK n K := by
    refine (diag_mem_maxK _).mpr fun i ↦ ?_
    have he : ‖(d i : K)‖ = ‖(e i : K)‖ := by
      simpa [e] using hπ.norm_eq_zpow (d i).ne_zero
    simp only [Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val,
      norm_mul, norm_inv, he]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (e i).ne_zero)
  refine ⟨⟨_, he⟩, ?_⟩
  change diag d = diag e * diag (e⁻¹ * d)
  rw [← map_mul, mul_inv_cancel_left]

lemma cartan_of_isUnif {π : Kˣ} (hπ : IsUnif (π : K)) (g : MGL n K) :
    ∃ (k k' : maxK n K) (a : Fin n → ℤ),
      Antitone a ∧ g = k.val * diag (fun i ↦ π ^ a i) * k'.val := by
  obtain ⟨k, k', d, rfl⟩ := exists_cartan_diag g
  let a := fun i ↦ ordInt (d i : K)
  let w := Tuple.sort (OrderDual.toDual ∘ a)
  let kw : maxK n K := ⟨_, weyl_mem_maxK w⟩
  have e : diag d = kw.val * diag (d ∘ w) * kw.val⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply Units.ext
    ext i j
    simp only [Units.val_mul, val_diag, diagonal_mul, mul_diagonal,
      kw, weyl_apply, Function.comp_apply]
    split
    · subst i; simp
    · simp
  obtain ⟨k'', he⟩ := diag_eq_pow_mul (d ∘ w) hπ
  refine ⟨k * kw, k'' * kw⁻¹ * k', a ∘ w, Tuple.monotone_sort (OrderDual.toDual ∘ a), ?_⟩
  rw [e, he]
  simp [mul_assoc, a]

/-- Nonarchimedean Cartan decomposition, existence. -/
lemma cartan (g : MGL n K) :
    ∃ (k k' : maxK n K) (a : Fin n → ℤ),
      Antitone a ∧ g = k.val * diag (fun i ↦ uniformizer K ^ a i) * k'.val :=
  cartan_of_isUnif (isUnif_uniformizer K) g

end OAI.NumberTheory.Langlands.MGL
