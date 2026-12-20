module

import Mathlib.Analysis.Matrix.Order

public import OAI.NumberTheory.RankCircuits.Marker.Plumb

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Growth ScaleSeq Igneous

open Matrix MatTrop

section
open scoped Matrix.Norms.Frobenius
open Grid

variable {I : Type*} [Fintype I] [DecidableEq I]

open scoped MatrixOrder in
lemma gram_sub (A : (Matrix I I ℝ)ˣ) (B : Matrix I I ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : c * ‖B * (A⁻¹).val‖^2 ≤ 1) :
    ∃ R : Matrix I I ℝ, ‖R‖ ≤ ‖A.val‖ ∧
      c • (Bᵀ * B) + R * Rᵀ = A.valᵀ * A.val := by
  have ps : 0 ≤ A.valᵀ * A.val - c • (Bᵀ * B) := by
    rw [nonneg_iff_posSemidef, posSemidef_iff_dotProduct_mulVec]
    constructor
    · rw [← conjTranspose_eq_transpose_of_trivial,← conjTranspose_eq_transpose_of_trivial B]
      exact (isHermitian_conjTranspose_mul_self _).sub
        ((isHermitian_conjTranspose_mul_self _).smul (IsSelfAdjoint.all _))
    intro x
    rw [star_trivial,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg]
    have e (M : Matrix I I ℝ) : x ⬝ᵥ (Mᵀ * M) *ᵥ x = vnorm (M *ᵥ x) ^ 2 := by
      rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,vnorm_sq]
    rw [e,e]
    have b := vnorm_mulVec (B * (A⁻¹).val) (A.val *ᵥ x)
    rw [mulVec_mulVec,mul_assoc,A.inv_mul,mul_one] at b
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vnorm_nonneg _) b 2) hc).trans
      (by rw [mul_pow,← mul_assoc]; exact mul_le_of_le_one_left (sq_nonneg _) h)
  obtain ⟨R,e⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp ps
  rw [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] at e
  refine ⟨R, le_of_sq_le_sq ?_ (norm_nonneg _), by rw [← e,add_sub_cancel]⟩
  rw [SPD.frob_sq_trace, ← e, trace_sub,trace_smul,smul_eq_mul,
    trace_mul_comm Bᵀ, trace_mul_comm A.valᵀ, ← SPD.frob_sq_trace, ← SPD.frob_sq_trace]
  exact sub_le_self _ (mul_nonneg hc (sq_nonneg _))
end

/-- Marker frame on columns. -/
@[internal] def brace (b : Tile) : HGL Col ℝ := wide (frame b)

@[scoped trop_trigger hfrob]
theorem brace_size (b : Tile) : (QS 700).Mod (hfrob (hm (brace b))) := by
  unfold brace wide
  exact blockGL_mod (by trop) (by trop [frame_bounds b]) (by trop) (by trop)

@[scoped trop_trigger hfrob]
theorem brace_inv_size (b : Tile) : (QS 700).Mod (hfrob (hm (brace b)⁻¹)) := by
  rw [brace,← wide_inv]
  exact blockGL_mod (by trop) (by trop [frame_bounds b]) (by trop) (by trop)

/-- Rate hedge (cost weights). -/
@[trop_unfold] abbrev hedge := (Q 900)⁻¹

theorem exists_reserve :
    ∃ R : Tile ⟶ᵢ HMatrix Col Col ℝ,
      ∀ b, hfrob (R b) ≤ hfrob (hm (brace b)) ∧
        hedge • (1 : HMatrix Col Col ℝ) + R b * htrans (R b) =
          htrans (hm (brace b)) * hm (brace b) := by
  suffices ∀ b, ∃ R : HMatrix Col Col ℝ,
      hfrob R ≤ hfrob (hm (brace b)) ∧
        hedge • (1 : HMatrix Col Col ℝ) + R * htrans R =
          htrans (hm (brace b)) * hm (brace b) by
    standardize with this
    exact Classical.skolem.mp this
  intro b
  have h : hedge * hfrob (hm (brace b)⁻¹)^2 ≤ 1 := by trop [brace_inv_size b]
  have p : 0 ≤ hedge := by trop
  generalize hb : brace b = A at *
  standardize with p h
  simpa only [transpose_one,mul_one] using gram_sub A 1 p (by rw [one_mul]; exact h)

/-- Gram reserve columns (for hedge). -/
def reserve : Tile ⟶ᵢ HMatrix Col Col ℝ := exists_reserve.choose

theorem reserve_size (b : Tile) : (QS 700).Mod (hfrob (reserve b)) := by
  unfold reserve; trop [(exists_reserve.choose_spec b).1, brace_size b]

theorem reserve_gram (b : Tile) :
    hedge • (1 : HMatrix Col Col ℝ) + reserve b * htrans (reserve b) =
      htrans (hm (brace b)) * hm (brace b) :=
  (exists_reserve.choose_spec b).2

end OAI.NumberTheory.RankCircuits.Harp
