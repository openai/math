module

public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Extending real positive matrices to complex scalars
-/

public section

namespace OAI.NumberTheory.Transcendence.Exponential
open Matrix
open scoped ComplexOrder

lemma isHermitian_map_ofReal_iff {n : Type*} (A : Matrix n n ℝ) :
    (A.map Complex.ofReal).IsHermitian ↔ A.IsHermitian := by
  unfold IsHermitian
  rw [← conjTranspose_map _ (by intro; simp)]
  exact (Matrix.map_injective Complex.ofReal_injective).eq_iff

variable {n : Type*} [Fintype n]

lemma re_dotProduct_mulVec_map_ofReal (A : Matrix n n ℝ) (z : n → ℂ) :
    (star z ⬝ᵥ A.map Complex.ofReal *ᵥ z).re =
      star (Complex.re ∘ z) ⬝ᵥ A *ᵥ (Complex.re ∘ z) +
      star (Complex.im ∘ z) ⬝ᵥ A *ᵥ (Complex.im ∘ z) := by
  simp [mulVec, dotProduct, Finset.sum_add_distrib]

private lemma re_real_dot (A : Matrix n n ℝ) (x : n → ℝ) :
    (star (Complex.ofReal ∘ x) ⬝ᵥ A.map Complex.ofReal *ᵥ (Complex.ofReal ∘ x)).re =
      star x ⬝ᵥ A *ᵥ x := by
  rw [re_dotProduct_mulVec_map_ofReal,
    show Complex.im ∘ Complex.ofReal ∘ x = 0 from rfl, mulVec_zero, dotProduct_zero, add_zero]
  rfl

lemma posSemidef_map_ofReal_iff (A : Matrix n n ℝ) :
    (A.map Complex.ofReal).PosSemidef ↔ A.PosSemidef := by
  constructor
  · rintro h
    refine posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(isHermitian_map_ofReal_iff _).mp h.isHermitian, fun x => ?_⟩
    rw [← re_real_dot]
    exact (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg _)).1
  · intro h
    have herm := (isHermitian_map_ofReal_iff _).mpr h.isHermitian
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨herm, fun z => ?_⟩
    refine Complex.nonneg_iff.mpr ⟨?_, (herm.im_star_dotProduct_mulVec_self z).symm⟩
    rw [re_dotProduct_mulVec_map_ofReal]
    exact add_nonneg (h.dotProduct_mulVec_nonneg _) (h.dotProduct_mulVec_nonneg _)

lemma posDef_map_ofReal_iff (A : Matrix n n ℝ) :
    (A.map Complex.ofReal).PosDef ↔ A.PosDef := by
  constructor
  · intro h
    refine posDef_iff_dotProduct_mulVec.mpr
      ⟨(isHermitian_map_ofReal_iff _).mp h.isHermitian, fun x hx => ?_⟩
    have ne : Complex.ofReal ∘ x ≠ 0 := fun e =>
      hx <| funext fun i => Complex.ofReal_eq_zero.mp (congrFun e i)
    rw [← re_real_dot]
    exact (Complex.pos_iff.mp (h.dotProduct_mulVec_pos ne)).1
  · intro h
    have herm := (isHermitian_map_ofReal_iff _).mpr h.isHermitian
    refine posDef_iff_dotProduct_mulVec.mpr ⟨herm, fun z hz => ?_⟩
    refine Complex.pos_iff.mpr ⟨?_, (herm.im_star_dotProduct_mulVec_self z).symm⟩
    rw [re_dotProduct_mulVec_map_ofReal]
    by_cases re : Complex.re ∘ z = 0
    · have im : Complex.im ∘ z ≠ 0 := fun im =>
        hz <| funext fun i => Complex.ext (congrFun re i) (congrFun im i)
      rw [re, mulVec_zero, dotProduct_zero, zero_add]
      exact h.dotProduct_mulVec_pos im
    · exact add_pos_of_pos_of_nonneg (h.dotProduct_mulVec_pos re)
        (h.posSemidef.dotProduct_mulVec_nonneg _)

end OAI.NumberTheory.Transcendence.Exponential
