module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.SingularValues
import OAI.NumberTheory.Transcendence.Schanuel.Spectrum.Norm

/-!
# Matrix isomorphisms from operator bounds

Bounds on a matrix and its inverse give a second-moment bound on the scaled log singular values.
The normalized log determinant supplies the centering condition for admissibility.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Spectrum
open scoped Topology Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

private lemma ok_of_logSVD (A : ThermalReg w) (M N : Mats A.toFrame A)
    (s : ∀ i, LogSVD (M i)) (h : ∀ i, M i * N i = 1)
    (a : Admissible w.U A.toFrame (fun i j => w.temp i * (s i).pitch j)) :
    OK w.U w.temp A A M N := by
  let d := ofStave A M s a
  have e : N = d.back := by
    funext i
    rw [← Matrix.one_mul (N i), ← d.backward i, Matrix.mul_assoc,
      mat_ofStave, h, Matrix.mul_one]
  rw [e]
  exact d.ok

private lemma admissible_of_operator_bounds (A : ThermalReg w) (M N : Mats A.toFrame A)
    (h : ∀ i, M i * N i = 1)
    (b : ∃ C : ℝ, ∀ᶠ i in w.U,
      ‖M i‖ ≤ Real.exp (C / w.temp i) ∧ ‖N i‖ ≤ Real.exp (C / w.temp i))
    (s : ∀ i, LogSVD (M i))
    (l : Tendsto (fun i => w.temp i * Real.log ‖(M i).det‖ / Fintype.card (A i)) w.U (𝓝 0)) :
    Admissible w.U A.toFrame (fun i j => w.temp i * (s i).pitch j) := by
  obtain ⟨C, bound⟩ := b
  apply Admissible.of_det A M s l
  refine ⟨C ^ 2, ?_⟩
  filter_upwards [bound] with i hi
  have hsq (j) : (w.temp i * (s i).pitch j)^2 ≤ C ^ 2 := by
    rw [sq_le_sq, abs_mul, abs_of_pos (w.temp_pos i)]
    refine le_trans ?_ (le_abs_self C)
    exact (le_div_iff₀' (w.temp_pos i)).mp ((s i).abs_pitch_le hi.1 (h i) hi.2 j)
  simpa using Finset.expect_le_expect (s := Finset.univ) (fun j _ => hsq j)

/-- If both reciprocal matrices have the stated operator bounds and the normalized
log determinant tends to zero, they define a matrix isomorphism. -/
lemma OK.of_operator_bounds (A : ThermalReg w) (M N : Mats A.toFrame A)
    (h : ∀ i, M i * N i = 1)
    (b : ∃ C : ℝ, ∀ᶠ i in w.U,
      ‖M i‖ ≤ Real.exp (C / w.temp i) ∧ ‖N i‖ ≤ Real.exp (C / w.temp i))
    (l : Tendsto (fun i => w.temp i * Real.log ‖(M i).det‖ / Fintype.card (A i)) w.U (𝓝 0)) :
    OK w.U w.temp A A M N :=
  ok_of_logSVD A M N (fun i => LogSVD.choose _
    (mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, h i⟩)) h
    (admissible_of_operator_bounds A M N h b _ l)

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
