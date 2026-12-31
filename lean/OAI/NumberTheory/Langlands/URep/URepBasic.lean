module

public import OAI.NumberTheory.Langlands.CompactURep

/-!
# Basic comparisons for unitary matrix representations
-/

open Matrix
open scoped InnerProductSpace ComplexConjugate

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.URep

variable {G : Type*} [Group G] [TopologicalSpace G] (X : URep G)

lemma rep_ρ : X.rep.ρ = X.act := rfl

@[simp] lemma dim_rep : X.rep.dim = X.dim :=
  finrank_euclideanSpace_fin

@[simp] lemma char_rep : X.rep.char = X.char := by
  funext g
  change LinearMap.trace ℂ X.Space (X.act g) = _
  rw [act_apply, toEuclideanLin_eq_toLin_orthonormal, trace_toLin_eq]
  rfl

lemma isContinuous_rep : X.rep.IsContinuous := by
  rintro (x : X.Space) (f : X.Space →ₗ[ℂ] ℂ)
  exact f.continuous_of_finiteDimensional.comp (X.continuous_act x)

lemma char_one : X.char 1 = X.dim := by simp [char]

lemma char_mul_comm (g h : G) : X.char (g * h) = X.char (h * g) := by
  simp only [char, map_mul]
  exact trace_mul_comm _ _

lemma char_conj (g h : G) : X.char (g * h * g⁻¹) = X.char h := by
  rw [char_mul_comm, inv_mul_cancel_left]

lemma char_inv (g : G) : X.char g⁻¹ = conj (X.char g) := by
  simp only [char, ρ_inv, trace_conjTranspose]
  rfl

lemma act_single (g : G) (i j : Fin X.dim) :
    X.act g (EuclideanSpace.single j 1) i = X.ρ g i j := by
  rw [act_apply, toEuclideanLin, toLpLin_apply]
  simp

lemma inner_single_act_single (g : G) (i j : Fin X.dim) :
    ⟪EuclideanSpace.single i 1, X.act g (EuclideanSpace.single j 1)⟫_ℂ = X.ρ g i j := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, act_single]

lemma norm_entry_le (g : G) (i j : Fin X.dim) : ‖X.ρ g i j‖ ≤ 1 := by
  rw [← act_single]
  exact (PiLp.norm_apply_le _ _).trans (le_of_eq (by simp))

lemma norm_char_le (g : G) : ‖X.char g‖ ≤ X.dim := by
  calc
    ‖X.char g‖ ≤ ∑ _i : Fin X.dim, (1 : ℝ) :=
      norm_sum_le_of_le Finset.univ (fun i _ ↦ X.norm_entry_le g i i)
    _ = X.dim := by simp

end OAI.NumberTheory.Langlands.URep
