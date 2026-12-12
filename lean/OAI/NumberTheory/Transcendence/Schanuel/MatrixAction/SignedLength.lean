module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Carry

/-!
# Length when paying for both signed queries
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval NNReal Alphabet

namespace MatrixAction

open DigitPhase

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]

open Complex

private theorem pay_positions {n : ℕ} (x : A (Line n)) :
    T.pay x (fun p => (p.1.frac : ℂ)) ≤ T.pay x (color true) + T.pay x (color false) ∧
    T.pay x (fun p => (p.2.frac : ℂ)) ≤ T.pay x (color true) + T.pay x (color false) := by
  constructor
  · have h : (fun p : Line n => (p.1.frac : ℂ)) =
        (1/2 : ℂ) • (color true + color false) := by
      funext p
      simp [color_eq]; ring
    rw [h]
    exact (T.pay_unit _ _ (by norm_num)).trans (T.pay_add ..)
  · have h : (fun p : Line n => (p.2.frac : ℂ)) =
        (-Complex.I/2 : ℂ) • (color true - color false) := by
      funext p
      simp [color_eq]
      linear_combination (p.2.frac : ℂ) * Complex.I_sq
    rw [h]
    exact (T.pay_unit _ _ (by norm_num)).trans (T.pay_sub ..)

theorem double_length [StateSpace.Facts] {n : ℕ} (hn : slots (Real.log k) ≤ n)
    {x : A (Line n)} (hx : Lower 0 x) :
    2 * Real.log k ≤
      A.length x + 20 + √(Real.log k) * (2 * (T.pay x (color true) + T.pay x (color false) + 2)) := by
  let e := Equiv.refl (Bits n × Bits n)
  obtain ⟨h₁,h₂⟩ := T.pay_positions x
  have g₁ := ((T.peel.bits_gain hn (hx.gradeQuotient e)).mono
    (add_le_add ((T.peel.q ..).trans h₁) le_rfl)).length
  have g₂ := ((T.peel.bits_gain hn (hx.gradeKernel e)).mono
    (add_le_add ((T.peel.k_only e hx _).trans h₂) le_rfl)).length
  linear_combination g₁ + g₂ + grade_length e x

end MatrixAction

end OAI.NumberTheory.Transcendence.Schanuel
