module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Espalier
import OAI.NumberTheory.Langlands.Probe.Angles

/-! # Geometry for positive grids -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Espalier

open Probe

public lemma one_le (d : ℕ) : 1 ≤ minimum d := by
  unfold minimum
  linarith

section

variable {d n : ℕ} {K : ℝ} {w : Unit → ℂ}
    (large : minimum d ≤ K)

include large

lemma geometry (hi : K ≤ (w ()).im)
    (hl : K * (w ()).im ≤ -(w ()).re)
    (hr : K * (w ()).im ≤ n + (w ()).re) : Geometry d n w := by
  let c : ℝ := 1000 * (d + 1)
  have cp : 0 < c := by unfold c; positivity
  have im : 1 ≤ (w ()).im := (one_le d).trans (large.trans hi)
  have j : 0 < (w ()).im := by linarith
  have edge : c * (w ()).im + d ≤ K * (w ()).im := by
    have le : (d : ℝ) ≤ K - c := by unfold c; unfold minimum at large; linarith
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg d) im,
      mul_le_mul_of_nonneg_right le j.le]
  have margin := mul_pos cp j
  have tiny (α : ℝ) (h : α ≤ c⁻¹) : d * α ≤ 1/1000 :=
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (by
      rw [← div_eq_mul_inv, div_le_iff₀ cp]; unfold c; linarith)
  refine ⟨fun _ => j, ?_, by linarith, by linarith, ?_, ?_, ?_⟩
  · exact_mod_cast (by linarith : (d : ℝ) ≤ n)
  · intro i h _
    obtain ⟨h1,h2⟩ : 0 ≤ (i () : ℝ) ∧ (i () : ℝ) ≤ n := by exact_mod_cast h
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by
      linarith [le_mul_of_one_le_left j.le ((one_le d).trans large)]⟩
  · intro i h
    have hi' : (i () : ℝ) ≤ d := by
      have : i () ≤ 0 + d := (h ()).2
      rw [zero_add] at this
      exact_mod_cast this
    simpa [left, realInt, one] using tiny _ (angle_far' (x := i ()) j cp (by linarith))
  · intro i h
    have hi' : (n : ℝ) - d ≤ i () := by
      have q : (n : ℤ) - d ≤ i () := (h ()).1
      have q' := (Int.cast_le (R := ℝ)).mpr q
      push_cast at q'
      exact q'
    simpa [right, realInt, one] using tiny _ (angle_far (x := i ()) j cp (by linarith))

variable (u : Zoom Unit) {z : ℂ}

public lemma trellis (s : SharpGrid K (u.origin ()) (u.step ()) n z) :
    Geometry d n (u.param (pt z)) ∧ (∀ i, K ≤ (u.param (pt z) i).im) ∧ 0 < z.im := by
  have pos := u.step_pos ()
  have hi : K ≤ (u.param (pt z) ()).im := by
    rw [Zoom.param_im]
    exact (le_div_iff₀ pos).mpr s.high
  refine ⟨geometry large hi ?_ ?_,fun _ => hi, ?_⟩
  · rw [Zoom.param_im, Zoom.param_re, ← neg_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ pos.le
    rw [neg_add']
    exact s.left
  · rw [Zoom.param_im, Zoom.param_re, ← sub_le_iff_le_add, ← mul_div_assoc, ← sub_div,
      div_le_iff₀ pos]
    simp only [pt]; linarith [s.right]
  · exact (mul_pos (one_pos.trans_le ((one_le d).trans large)) pos).trans_le s.high

end

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Espalier
