module

public import OAI.NumberTheory.Langlands.Harmonic.Positivity
public import OAI.NumberTheory.Langlands.Harmonic.Act
import OAI.NumberTheory.Langlands.Schatten.Compact
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Diagonal discontinuity and nonexistence of coevaluation

Paper 3, remarks following ring:positive.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Arena FundamentalCurve Context CategoryTheory
open scoped InnerProductSpace PTensor

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)
  {C : H.CrystalR 2}

lemma no_coevaluation (h : ¬FiniteDimensional ℂ H) (t : H.MixedTrace) (v : H ⊗π[ℂ] H) :
    H.mixedAct v ≠ ContinuousLinearMap.id _ _ := by
  intro e
  have := t.nuclear v
  rw [e] at this
  exact h (FiniteDimensional.of_isCompactOperator_id this.isCompactOperator)

lemma arbitrary_orthonormal (h : ¬FiniteDimensional ℂ H) (m : ℕ) :
    ∃ u : Fin m → H, Orthonormal ℂ u := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  cases finite_or_infinite w
  · let := Fintype.ofFinite w
    exact False.elim (h (Module.Finite.of_basis b.toOrthonormalBasis.toBasis))
  · let j := Infinite.natEmbedding w
    exact ⟨_, b.orthonormal.comp (j ∘ Fin.val) (j.injective.comp Fin.val_injective)⟩

lemma tufted_box (hc : H.Tufted C) (a b c d : H.unary) :
    ⟪C.i (box a b), C.i (box c d)⟫_ℂ = ⟪a, c⟫_ℂ * ⟪b, d⟫_ℂ := by
  have e := hc (Fin.cons a fun _ => b) (Fin.cons c fun _ => d)
  rw [H.tuft_succ, H.tuft_succ, H.tuft_one, H.tuft_one, Fin.prod_univ_two] at e
  exact e

open Context in
/-- Thus pullback to diagonal (even in degree two) cannot be bounded
for Hilbert norms: the target here is unary with orientation unit. -/
lemma diagonal_growth (hc : H.Tufted C) {m} (u : Fin m → H) (hu : Orthonormal ℂ u) :
    let x := ∑ i, box (H.q.form (u i)) (H.q.form (H.quat.J (u i)))
    (H.R 2).gr.Homog 2 x ∧
    ‖C.i x‖ ^ 2 = (m : ℝ) ∧
    H.pullR (n := 2) (toFree fun _ => coord (free (TimeGroup K) 1) 0) x = (m : ℂ) • H.ornt := by
  simp only [map_sum]
  refine ⟨((H.R 2).gr.piece 2).sum_mem (fun i _ =>
    homog_box (H.q.homog_form _) (H.q.homog_form _)), ?_, ?_⟩
  · rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
    simp [inner_sum, H.tufted_box hc, H.inner_unary, H.quat.inner_J,
      orthonormal_iff_ite.mp hu]
  · have : ∑ _ : Fin m, H.ornt = (m : ℂ) • H.ornt := by simp [Nat.cast_smul_eq_nsmul]
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pullR_box]
    simp
    change H.q.form _ * H.q.form _ = _
    rw [H.form_mul_form, H.quat.omega_apply, H.quat.inner_J, orthonormal_iff_ite.mp hu]
    simp

end OAI.NumberTheory.Langlands.Harmonic
