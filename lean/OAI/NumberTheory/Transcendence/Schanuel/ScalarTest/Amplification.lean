module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Amplification
public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Column

/-!
# Amplification on a deep bus
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Growth Filter DigitPhase
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

namespace ScalarTest

open scoped Matrix

private theorem row {α : Type} [Fintype α] [DecidableEq α]
    {g : Matrix α α ℂ} (h : InversePair g gᴴ) (j : α) :
    ∑ i, ‖g j i‖ ^ 2 ≤ 1 := by
  have e := Matrix.ext_iff.mpr h.right j j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at e
  apply le_of_eq
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, starRingEnd_apply] using e

theorem unitary_disp [StateSpace.Facts] (haw : PhaseTest.PhaseAttainment) (W : ScalarTest M) (s : Bool)
    (J : ι → Type) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (g : ∀ i, Matrix (J i) (J i) ℂ) (hg : ∀ i, InversePair (g i) (g i)ᴴ) :
    M.eval (fun i =>
      let z : M.arena i (ComplexDigits (M.N i) (J i)) := Circuit.packPi fun _ => W.rawTest s M.N i
      StateSpace.displacement (ComplexDigits.round (g i)) z z ^ 2 / Fintype.card (J i)) = 0 := by
  obtain ⟨B,_,h⟩ := MatrixAction.halo haw W.C
  have he : M.eval (fun i => MatrixAction.ampError B (M.k i)) = 0 := by
    unfold MatrixAction.ampError
    change M.eval (fun i => _ + √(M.r i) * _) = 0
    rw [Scale.eval_add, DigitScale.eval_const, eval_sqrt_mul (negligible_const ..), zero_add]
  apply le_antisymm _ (M.eval_nonneg (.of_forall fun _ => div_nonneg (sq_nonneg _) (by positivity)))
  rw [← abs_zero, ← he, ← Scale.eval_abs]
  apply M.eval_mono
  filter_upwards [broad_N M, dyadic_tiny_N M] with i hn ht
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (J i))).eq_or_lt with he|hp
  · rw [← he, div_zero]; apply abs_nonneg
  · refine le_trans ?_ (le_abs_self _)
    exact (div_le_iff₀' hp).mpr
      ((h (W.actionFamily i) s _).amp hn ht _ (row (hg i)))

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
