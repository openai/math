module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Likely
import Mathlib.Tactic.Linarith

/-!
# A sample close to the ensemble and with good self slack

Given a sample w, let r w represent

    penalty(Y_w) + pair(Y_w,Y_w) - test(Y_w)

(or a real upper bound thereof). Assume supporting inequalities

    0 ≤ penalty(Z) + E pair(Y_v,Z) - test(Z) + 3δ⁴,

just at Z = Y_w; and the expected self residual is ≤ 8δ⁴.
Then with high probability r w is small and Y_w close on
average to Y_v.

-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

variable {Ω : Type*} {p : FinLaw Ω} {δ : ℝ}


private theorem avg_small (hd : 0 < δ) (d : Ω → ℝ)
    (h : p.expect (fun v => d v ^ 2) ≤ 200 * δ^2) :
    p.expect d ≤ 15 * δ := by
  have b := p.expect_mono (f := fun v => 30 * δ * d v)
    (g := fun v => d v ^ 2 + (15 * δ)^2)
    (fun v _ => by nlinarith [sq_nonneg (d v - 15 * δ)])
  rw [p.expect_const_mul, p.expect_add, p.expect_const] at b
  nlinarith

theorem detect (hd : 0 < δ) (h1 : δ < 1)
    (K d : Ω → Ω → ℝ)
    (he : ∀ v w, d v w ^ 2 = K v v - 2 * K v w + K w w)
    (hl : ∀ v w, K w w - K v w ≤ d v w)
    (r : Ω → ℝ)
    (hn : ∀ w, 0 ≤ r w + 3 * δ^4 - K w w + p.expect (fun v => K v w))
    (hr : p.expect r ≤ 8 * δ^4) :
    Likely p δ (fun w => r w ≤ 115 * δ ∧ p.expect (fun v => d v w) ≤ 15 * δ) := by
  let q w := r w + 3 * δ^4 + 2⁻¹ * (p.expect (fun v => K v v) - K w w)
  have eqn (w) : p.expect (fun v => d v w ^ 2) =
      p.expect (fun v => K v v) - 2 * p.expect (fun v => K v w) + K w w := by
    simp_rw [he]
    rw [p.expect_add, p.expect_const, p.expect_sub, p.expect_const_mul]
  have pos (w) := p.expect_nonneg (fun v _ => sq_nonneg (d v w))
  have le (w) : p.expect (fun v => d v w ^ 2) ≤ 2 * q w := by
    rw [eqn]
    unfold q
    linarith [hn w]
  refine ⟨q,fun w => by linarith [pos w, le w],?_,fun w hw => ?_⟩
  · unfold q
    rw [p.expect_add, p.expect_add, p.expect_const_mul 2⁻¹, p.expect_sub,
      p.expect_const, p.expect_const]
    linarith
  have b := avg_small hd (fun v => d v w) ((le w).trans (by linarith))
  have c := p.expect_mono (fun v _ => hl v w)
  rw [p.expect_sub, p.expect_const] at c
  unfold q at hw
  refine ⟨?_, b⟩
  nlinarith [pos w, eqn w, sq_nonneg (δ^2)]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
