module

public import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps
public import OAI.NumberTheory.Langlands.ED.Family
import OAI.NumberTheory.Langlands.ED.Rect

/-! # Reading an affine tape rank -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WindUp

open ArithmeticIntersections Arith ED
open scoped Ac InnerProductSpace

open Width

variable {d : Type} [Fintype d]

lemma form_ext (F G : Matrix d d ℂ →ₗ[ℂ] ℂ)
    (h : ∀ x y, F (dir x y) = G (dir x y)) : F = G := by
  classical
  apply LinearMap.ext
  intro W
  have : W = ∑ i, dir (W i) (Pi.single i 1) := by
    ext i j
    simp [Matrix.sum_apply, dir_apply, Pi.single_apply]
  rw [this, map_sum, map_sum]
  simp_rw [h]

lemma mat_axis (i : d) :
    (diag (Pi.basisFun ℚ d i)).mat = dir (Pi.basisFun ℂ d i) (Pi.basisFun ℂ d i) := by
  classical
  ext j k
  change GaussRat.toComplex
    (Matrix.diagonal (fun a => (Pi.basisFun ℚ d i a : GaussRat)) j k) = _
  simp [dir_apply, Matrix.diagonal_apply, Pi.basisFun_apply, Pi.single_apply]
  split_ifs <;> simp_all

lemma axis_mem {D : Set (Width d)} (h : IsDomain D) (z : 0 ∈ D) (i : d) :
    diag (Pi.basisFun ℚ d i) ∈ D := by
  classical
  have p (j) : 0 ≤ Pi.basisFun ℚ d i j := by
    simp [Pi.basisFun_apply, Pi.single_apply]
    split <;> simp
  simpa using h.add_diag z (Pi.basisFun ℚ d i) p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (v : (d → ℂ) →ₗ[ℂ] E)

lemma score_axis (i : d) :
    score v (diag (Pi.basisFun ℚ d i)) = ‖v (Pi.basisFun ℂ d i)‖^2 := by
  change (scoreC v (diag _).mat).re = _
  rw [mat_axis, scoreC_dir]
  simp [pow_two]

variable [Division] [PencilExtension.{0}] {R : Arith} {s : Scalar R}
variable {D : Set (Width d)} {T : Diagram d R.B}

theorem rank_of_gram (hs : s.Valid) (h : s.Vertical D T)
    (gram : ∀ x y, vgram D T x y = ⟪v y,v x⟫_ℂ)
    {W} (hw : W ∈ D) : brank (T W) = brank (T 0) + score v W := by
  obtain ⟨M,hM⟩ := h.affine
  have form : M = scoreC v := form_ext _ _ fun x y => by
    rw [scoreC_dir, ← gram, vgram, dxy, zero_add, hM, add_sub_cancel_left]
  have e := hM W.mat
  have r := (h.family hs).isRank
  rw [r.eval hw, ← mat_zero, r.eval h.zero, form,
    show scoreC v W.mat = score v W from scoreC_width v W] at e
  exact_mod_cast e

end OAI.NumberTheory.Langlands.FundamentalCurve.WindUp
