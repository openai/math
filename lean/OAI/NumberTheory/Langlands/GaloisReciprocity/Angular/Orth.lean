module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Budget
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Euclidean norm and rotations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

variable {r : ℕ}

/-- Linear equivalence to Euclidean space with the same coordinates. -/
abbrev euclidean : Vec r ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
  (EuclideanSpace.equiv (Fin r) ℝ).symm.toLinearEquiv

def len (x : Vec r) : ℝ :=
  ‖euclidean x‖

lemma len_nonneg (x : Vec r) : 0 ≤ len x := norm_nonneg _

lemma len_add (x y : Vec r) : len (x+y) ≤ len x + len y := by
  rw [len, map_add]
  exact norm_add_le ..

lemma len_neg (x : Vec r) : len (-x) = len x := by
  simp [len]

lemma len_sub (x y : Vec r) : len (x-y) ≤ len x + len y := by
  simpa [len_neg, sub_eq_add_neg] using len_add x (-y)

lemma len_smul (c : ℝ) (x : Vec r) : len (c • x) = |c| * len x := by
  rw [len, map_smul, norm_smul, len, Real.norm_eq_abs]

@[simp] lemma len_zero : len (0 : Vec r) = 0 := by simp [len]

lemma abs_le_len (x : Vec r) (i) : |x i| ≤ len x :=
  PiLp.norm_apply_le (euclidean x) i

lemma euclidean_dot (x y : Vec r) : inner ℝ (euclidean x) (euclidean y) = x ⬝ᵥ y := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change inner ℝ (x i) (y i) = _
  simp [mul_comm]

lemma len_le {x : Vec r} {a : ℝ} (ha : 0 ≤ a) (hx : ∀ i, |x i| ≤ a) :
    len x ≤ r * a := by
  by_cases h : len x ≤ 0
  · exact h.trans (by positivity)
  rw [← mul_le_mul_iff_left₀ (lt_of_not_ge h), ← sq, len,
    ← real_inner_self_eq_norm_sq, euclidean_dot, dotProduct]
  have hi (i) : x i * x i ≤ a * len x :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul (hx i) (abs_le_len x i) (abs_nonneg _) ha)
  simpa [mul_assoc, len] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

private lemma dot_zero (x : Vec r) : x ⬝ᵥ x = 0 ↔ x = 0 := by
  rw [← euclidean_dot, inner_self_eq_zero, EmbeddingLike.map_eq_zero_iff]

namespace Orthogonal

variable {U : Vec r → Vec r} (h : Orthogonal U)

include h

lemma map_add (x y) : U (x+y) = U x + U y := by
  rw [← sub_eq_zero, ← dot_zero]
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, h _ _]
  ring

lemma map_smul (c : ℝ) (x) : U (c • x) = c • U x := by
  rw [← sub_eq_zero, ← dot_zero]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, h _ _,
    smul_eq_mul]
  ring

/-- As a linear map. -/
def lin (h : Orthogonal U) : Vec r →ₗ[ℝ] Vec r :=
  { toFun := U, map_add' := h.map_add, map_smul' := h.map_smul }

/-- As an isometry of Euclidean space. -/
def iso (h : Orthogonal U) :
    EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
  (euclidean.toLinearMap.comp (h.lin.comp euclidean.symm.toLinearMap)).isometryOfInner (by
    rintro x y
    change inner ℝ (euclidean (U (euclidean.symm x))) (euclidean (U (euclidean.symm y))) = _
    rw [euclidean_dot, h, ← euclidean_dot, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply])

lemma iso_euclidean (x) : h.iso (euclidean x) = euclidean (U x) := by
  change euclidean (U (euclidean.symm (euclidean x))) = _
  rw [LinearEquiv.symm_apply_apply]

lemma len_eq (x) : len (U x) = len x := by
  rw [len, ← h.iso_euclidean, h.iso.norm_map, len]

end Orthogonal

lemma len_bd {L : ℝ} {x : Vec r} {k : ℤ} (hr : (r : ℝ) ≤ Real.exp L)
    (hx : ∀ i, BD L k (x i)) :
    len x ≤ cost L (1+k) := by
  rw [cost_add, cost_one]
  exact (len_le (cost_pos ..).le fun i => (hx i).abs_le).trans
    (mul_le_mul_of_nonneg_right hr (cost_pos ..).le)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
