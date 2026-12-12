module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.LowerBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Variation

/-!
# Small shear finite length detection

The short digit tested by harmonic propagation pays for a fixed fraction
of the width scale. No purity hypothesis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval Alphabet

namespace MatrixAction

open DigitPhase

variable {A : StateSpace} {k C₀ : ℝ} {T : MatrixAction A k C₀} {n : ℕ}

/-- Softness hypothesis needed by the tick comparison. -/
def ShearBound (T : MatrixAction A k C₀) : Prop :=
  ∀ (n : ℕ) {x : A (Bits n)}, Lower 0 x →
    Soft (Q := Bits n × Fin 2) (T.bill x 1)

variable [StateSpace.Facts]

theorem Peel.gold (p : T.Peel) (w : T.ShearBound)
    (hn : slots (Real.log k) ≤ n)
    {β t : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1)
    (ht : Real.exp (-(k ^ β)) ≤ t) (ht' : t ≤ 1)
    (s : Bool) {x : A (Line n)} (hx : Lower 0 x) :
    Gain x ((1 - β)/2 * Real.log k) (T.pay x ((t:ℂ) • color s) + 42) := by
  have hk : 0 < k := zero_lt_one.trans_le T.one_le_k
  have hl : 0 ≤ Real.log k := Real.log_nonneg T.one_le_k
  let r := (1 - β)/2 * Real.log k
  have hr : 0 ≤ r := mul_nonneg (by linarith [hβ.2]) hl
  have hr' : r ≤ Real.log k := mul_le_of_le_one_left hl (by linarith [hβ.1])
  have ht₀ : 0 < t := (Real.exp_pos _).trans_le ht
  have ht₁ : ‖(t:ℂ)‖ ≤ 1 := by simpa [abs_of_pos ht₀] using ht'

  obtain ⟨y,s₁⟩ := p.slice_axis hx ht₁
    (show ‖twist s Complex.I‖ ≤ 4 by rw [norm_twist, Complex.norm_I]; norm_num)
  obtain ⟨z,s₂⟩ := p.slice_digit ((slots_mono hr').trans hn) s₁.lower ht₁
  rw [funext (color_eq s), show (42:ℝ) = 8+(2+32) by norm_num]
  apply s₁.pull
  apply s₂.pull

  have hb : 1 ≤ k ^ β := Real.one_le_rpow T.one_le_k hβ.1
  have hm : ((2:ℝ)^slots r)^2 * k ^ β ≤ k := by
    apply le_trans (b := (Real.exp r)^2 * k ^ β)
    · gcongr; exact mesh_le hr
    rw [Real.rpow_def_of_pos hk, sq, ← Real.exp_add, ← Real.exp_add,
      show r + r + Real.log k * β = Real.log k by unfold r; ring, Real.exp_log hk]
  have hm' : ((2:ℝ)^slots r)^2 ≤ k :=
    (le_mul_of_one_le_right (by positivity) hb).trans hm
  have hc : 8 * (((2:ℝ)^slots r)^2 / k) * (3 - Real.log t) ≤ 32 := by
    have h : 3 - Real.log t ≤ 4 * k ^ β := by
      linarith [(Real.le_log_iff_exp_le ht₀).mpr ht]
    apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
    field_simp
    linarith

  refine gain_of_digit z (width_slots_le hr)
    ((slots_residue r).trans (by linarith)) (add_nonneg (T.pay_nonneg ..) (by norm_num)) ?_
  exact (T.dawn_length ht₀ ht' hm' s₂.lower (w _ s₂.lower)).trans (by
    gcongr
    exact le_rfl)

end MatrixAction
end OAI.NumberTheory.Transcendence.Schanuel
