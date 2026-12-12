module

public import OAI.NumberTheory.Transcendence.Schanuel.Spectrum.SingularValues
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Pitch bounds and Hilbert operator norm

For full-row-rank matrices, the operator norm is the largest exponential pitch.
And the smallest pitch controls the smallest norm of a right inverse.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Spectrum
open Matrix
open scoped Matrix.Norms.L2Operator

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

theorem norm_gram (A : Matrix X Y ℂ) : ‖A * Aᴴ‖ = ‖A‖ ^ 2 := by
  simpa only [conjTranspose_conjTranspose, l2_opNorm_conjTranspose, sq]
    using l2_opNorm_conjTranspose_mul_self Aᴴ

theorem norm_mul_right (A : Matrix X Y ℂ) {U : Matrix Y Z ℂ} (h : U * Uᴴ = 1) :
    ‖A * U‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← norm_gram, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc U, h, Matrix.one_mul, norm_gram]

theorem norm_mul_left {U : Matrix X Y ℂ} (h : Uᴴ * U = 1) (A : Matrix Y Z ℂ) :
    ‖U * A‖ = ‖A‖ := by
  rw [← l2_opNorm_conjTranspose, conjTranspose_mul, norm_mul_right, l2_opNorm_conjTranspose]
  rwa [conjTranspose_conjTranspose]

theorem norm_keys_le {w : X → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    ‖keys w‖ ≤ r ↔ ∀ i, Real.exp (w i) ≤ r := by
  rw [keys, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hr]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem norm_keys_le_exp {w : X → ℝ} {a : ℝ} :
    ‖keys w‖ ≤ Real.exp a ↔ ∀ i, w i ≤ a := by
  simp only [norm_keys_le (Real.exp_pos a).le, Real.exp_le_exp]

namespace LogSVD

variable {M : Matrix X Y ℂ} {a : ℝ}

theorem norm_keys (s : LogSVD M) : ‖keys s.pitch‖ = ‖M‖ := by
  conv_rhs => rw [s.eq_mul]
  rw [norm_mul_right _ s.right_mul, norm_mul_left s.mul_left]

theorem exp_pitch_le (s : LogSVD M) (i : X) : Real.exp (s.pitch i) ≤ ‖M‖ :=
  (norm_keys_le (norm_nonneg M)).mp s.norm_keys.le i

theorem norm_le_exp (s : LogSVD M) : ‖M‖ ≤ Real.exp a ↔ ∀ i, s.pitch i ≤ a := by
  rw [← s.norm_keys, norm_keys_le_exp]

end LogSVD

theorem norm_le_one {U : Matrix X Y ℂ} (h : U * Uᴴ = 1) : ‖U‖ ≤ 1 := by
  rw [← Real.exp_zero, (LogSVD.iso U h).norm_le_exp]
  exact fun _ => le_rfl

namespace LogSVD

variable {M : Matrix X Y ℂ} {a : ℝ}

omit [DecidableEq Y] in
theorem norm_left_le (s : LogSVD M) : ‖s.left‖ ≤ 1 := norm_le_one s.left_mul
theorem norm_right_le (s : LogSVD M) : ‖s.right‖ ≤ 1 := norm_le_one s.right_mul

theorem norm_twin (s : LogSVD M) : ‖s.twin‖ = ‖keys (-s.pitch)‖ := by
  rw [twin, norm_mul_right, norm_mul_left]
  · rw [conjTranspose_conjTranspose, s.right_mul]
  · rw [conjTranspose_conjTranspose, s.mul_left]

theorem norm_twin_le_exp (s : LogSVD M) :
    ‖s.twin‖ ≤ Real.exp a ↔ ∀ i, -s.pitch i ≤ a := by
  rw [s.norm_twin, norm_keys_le_exp]
  rfl

omit [DecidableEq Y] in
theorem twin_mul (s : LogSVD M) : s.twin * M = s.rightᴴ * s.right := by
  conv_lhs => rhs; rw [s.eq_mul]
  rw [twin, Matrix.mul_assoc, Matrix.mul_assoc s.left,
    ← Matrix.mul_assoc s.leftᴴ, s.mul_left, Matrix.one_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (keys _), keys_neg_mul, Matrix.one_mul]

theorem norm_twin_min (s : LogSVD M) {N : Matrix Y X ℂ} (h : M * N = 1) :
    ‖s.twin‖ ≤ ‖N‖ := by
  rw [← Matrix.mul_one s.twin, ← h, ← Matrix.mul_assoc, s.twin_mul,
    Matrix.mul_assoc, norm_mul_left (U := s.rightᴴ)]
  · exact (l2_opNorm_mul ..).trans (mul_le_of_le_one_left (norm_nonneg _) s.norm_right_le)
  · rw [conjTranspose_conjTranspose, s.right_mul]

theorem abs_pitch_le (s : LogSVD M) (hM : ‖M‖ ≤ Real.exp a) {N : Matrix Y X ℂ}
    (h : M * N = 1) (hN : ‖N‖ ≤ Real.exp a) (i : X) : |s.pitch i| ≤ a :=
  abs_le.mpr ⟨neg_le.mp (s.norm_twin_le_exp.mp ((s.norm_twin_min h).trans hN) i),
    s.norm_le_exp.mp hM i⟩

theorem abs_pitch_iff (s : LogSVD M) :
    (∀ i, |s.pitch i| ≤ a) ↔
      ‖M‖ ≤ Real.exp a ∧ ∃ N : Matrix Y X ℂ, M * N = 1 ∧ ‖N‖ ≤ Real.exp a := by
  constructor
  · intro hs
    exact ⟨s.norm_le_exp.mpr (fun i => (abs_le.mp (hs i)).2),
      s.twin, s.mul_twin, s.norm_twin_le_exp.mpr (fun i => neg_le.mpr (abs_le.mp (hs i)).1)⟩
  · rintro ⟨hM, N, h, hN⟩
    exact s.abs_pitch_le hM h hN

end LogSVD

omit [DecidableEq Y]

/-- Collapsed total log-volume at thermal parameter one, useful at other parameters by scaling. -/
def depth (M : Matrix X Y ℂ) := Real.log ‖(M * Mᴴ).det‖ / 2

theorem LogSVD.depth_eq {M : Matrix X Y ℂ} (s : LogSVD M) :
    depth M = ∑ i, s.pitch i := by
  rw [depth, s.log_gram]
  ring

theorem depth_of_iso (M : Matrix X Y ℂ) (h : M * Mᴴ = 1) : depth M = 0 := by
  simp [depth, h]

theorem depth_square (M : Matrix X X ℂ) : depth M = Real.log ‖M.det‖ := by
  rw [depth, det_mul, det_conjTranspose, norm_mul, norm_star, ← sq, Real.log_pow]
  push_cast
  ring

theorem depth_mul_of_surjective {A : Matrix X X ℂ} {M : Matrix X Y ℂ}
    (h : Function.Surjective (A * M).mulVec) : depth (A * M) = depth A + depth M := by
  have he : ((A * M) * (A * M)ᴴ).det = (A * Aᴴ).det * (M * Mᴴ).det := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc M,
      det_mul, det_mul, det_mul]
    ring
  have k := (LogSVD.choose _ h).gram_det_ne_zero
  rw [he, mul_ne_zero_iff] at k
  rw [depth, he, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr k.1)
    (norm_ne_zero_iff.mpr k.2), add_div, depth, depth]

/-- If a full-row-rank matrix lies over two isometric row matrices, their
rows differ by a unitary matrix. -/
theorem row_change_unitary {U V : Matrix X Y ℂ}
    (hu : U * Uᴴ = 1) (hv : V * Vᴴ = 1) {A B : Matrix X X ℂ}
    (ha : Function.Surjective A.mulVec) (h : A * U = B * V) :
    ∃ R : Matrix X X ℂ, R * Rᴴ = 1 ∧ U = R * V := by
  obtain ⟨A', ha'⟩ := mulVec_surjective_iff_exists_right_inverse.mp ha
  have he : U = A' * B * V := by
    rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, mul_eq_one_comm.mp ha', Matrix.one_mul]
  refine ⟨_, ?_, he⟩
  rw [he, conjTranspose_mul, Matrix.mul_assoc (A' * B),
      ← Matrix.mul_assoc V, hv, Matrix.one_mul] at hu
  exact hu

theorem LogSVD.right_change {A : Matrix X X ℂ} {M N : Matrix X Y ℂ}
    (s : LogSVD M) (t : LogSVD N) (h : N = A * M) :
    ∃ R : Matrix X X ℂ, R * Rᴴ = 1 ∧ t.right = R * s.right := by
  refine row_change_unitary t.right_mul s.right_mul
    (A := t.left * keys t.pitch) (B := A * (s.left * keys s.pitch)) ?_ ?_
  · exact mulVec_surjective_iff_exists_right_inverse.mpr
      ⟨keys (-t.pitch) * t.leftᴴ, by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (keys t.pitch),
          keys_mul_neg, Matrix.one_mul, t.left_mul]⟩
  · rw [← t.eq_mul, Matrix.mul_assoc A, ← s.eq_mul]
    exact h

omit [DecidableEq Z]

/-- Gram for switching on an additional family of columns vs identity. -/
theorem depth_switch {M : Matrix X Y ℂ} (s : LogSVD M)
    {N : Matrix X Z ℂ} (h : N * Nᴴ = 1 + M * Mᴴ) :
    depth N = ∑ i, Real.log (1 + Real.exp (2 * s.pitch i)) / 2 := by
  have h1 : N * Nᴴ = s.left * (1 + keys (s.pitch + s.pitch)) * s.leftᴴ := by
    rw [h, s.gram, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, s.left_mul]
  have h2 : 1 + keys (s.pitch + s.pitch) =
      diagonal (fun i => ((1 + Real.exp (2 * s.pitch i) : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, keys_apply, diagonal_apply, two_mul, Pi.add_apply]
    split
    · push_cast; rfl
    · rw [add_zero]
  rw [depth, h1, det_mul, det_mul, mul_right_comm, ← det_mul, s.left_mul, det_one,
    one_mul, h2, det_diagonal, norm_prod]
  have hz (i : X) :
      ‖((1 + Real.exp (2 * s.pitch i) : ℝ) : ℂ)‖ = 1 + Real.exp (2 * s.pitch i) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  simp_rw [hz]
  rw [Real.log_prod (by intros; positivity), Finset.sum_div]

theorem depth_switch_bounds {M : Matrix X Y ℂ} (s : LogSVD M)
    {N : Matrix X Z ℂ} (h : N * Nᴴ = 1 + M * Mᴴ) :
    depth N - ∑ i, max (s.pitch i) 0 ∈
      Set.Icc 0 (Fintype.card X * (Real.log 2 / 2)) := by
  rw [depth_switch s h, ← Finset.sum_sub_distrib]
  constructor
  · apply Finset.sum_nonneg
    intro i _
    have ha : Real.exp (2 * s.pitch i) ≤ 1 + Real.exp (2 * s.pitch i) :=
      le_add_of_nonneg_left zero_le_one
    have hb : 1 ≤ 1 + Real.exp (2 * s.pitch i) :=
      le_add_of_nonneg_right (Real.exp_pos _).le
    have h1 := Real.log_le_log (Real.exp_pos _) ha
    rw [Real.log_exp] at h1
    have h2 := Real.log_nonneg hb
    rw [sub_nonneg, max_le_iff]
    constructor <;> linarith only [h1, h2]
  · rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i _
    have h' : 1 + Real.exp (2 * s.pitch i) ≤ 2 * Real.exp (2 * max (s.pitch i) 0) := by
      rw [two_mul (Real.exp _)]
      exact add_le_add (Real.one_le_exp (by positivity))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)))
    have h1 := Real.log_le_log (by positivity) h'
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h1
    linarith only [h1]

end OAI.NumberTheory.Transcendence.Schanuel.Spectrum
