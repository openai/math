module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.DyadicShift
import OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Cylinder

/-!
# Detecting exponential-scale variation by the tick
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval Alphabet

namespace MatrixAction

open DigitPhase Filter

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]

variable {n : ℕ}

private theorem digitPhase_psh (x : A (Bits n))
    (h : Soft (Q := Bits n × Fin 2) (T.bill x 1)) :
    Subharmonic (fun z => T.bill x 1 (digitPhase n z)) Set.univ := by
  simp_rw [T.digitPhase_eq]
  let w (a : Bits n) : ℂ := a.frac
  let f (z : ℂ) (a : Bits n) := (2 ^ n)^2 / k * z * w a
  change Subharmonic (fun z => T.fee x 1 w (f z)) _
  exact {
    continuousOn := T.fee_continuousOn x 1 w h (by intro; unfold f; fun_prop)
    local_le z _ := Eventually.of_forall fun r => by
      rw [avg_eq_integral]
      simpa using (T.fee_holo 1 w (.const _ x) (fun _ => h) (fun u => f (z + r * u))
        (by intro; unfold f; fun_prop) (by intro; unfold f; fun_prop)).2 }

/-- The digit-length estimate still works with an exponentially attenuated query.
We use `t/2` as radius in the cylinder estimate. -/
theorem dawn_length [StateSpace.Facts] {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hk : (2 ^ n)^2 ≤ k)
    {x : A (Bits n)} (hx : Lower 0 x)
    (h : Soft (Q := Bits n × Fin 2) (T.bill x 1)) :
    width (Bits n) ≤ A.length x + √(width (Bits n)) *
      (T.pay x ((t:ℂ) • fun a => (a.frac : ℂ)) + 8 * ((2 ^ n)^2 / k) * (3 - Real.log t)) := by
  apply T.tick_length hx
  have hk' : 0 < k := zero_lt_one.trans_le T.one_le_k
  have hn : 0 < ((2^n)^2 / k) := by positivity
  let d (a : Bits n) : ℂ := a.frac
  have hc : ‖(2^n : ℂ)^2 / k‖ = (2^n)^2 / k := by
    simp [abs_of_pos hk']
  refine (corona (T.digitPhase_psh x h) ?_ (b := 2 * ((2^n)^2 / k)) (by positivity) ?_
    (D := T.pay x ((t:ℂ) • d)) (half_pos ht) (by gcongr) ?_ _ (re_tick n)).trans ?_
  · intro _ _ e; rw [digitPhase_congr n e]
  · let y := A.anchor (Bits n) 1
    refine ⟨2 * dist x y, fun z => (T.bill_dist x y ..).trans ?_⟩
    rw [add_comm, mul_assoc 2]
    apply add_le_add le_rfl
    refine (T.digitPhase_price ..).trans (T.pay_anchor_le fun a => ?_)
    rw [Pi.smul_apply, norm_smul, norm_mul, hc, Complex.norm_real,
      Real.norm_of_nonneg a.frac_nonneg]
    exact mul_le_of_le_one_right (by positivity) a.frac_lt_one.le
  · intro z hz
    refine (T.digitPhase_price ..).trans ?_
    have ht'' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [← div_mul_cancel₀ ((2^n)^2 / k * z) ht'', mul_smul]
    apply T.pay_unit
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, norm_mul, hc]
    exact (div_le_one ht).mpr ((mul_le_of_le_one_left (norm_nonneg z)
      ((div_le_one hk').mpr hk)).trans (by linarith))
  · rw [Real.log_div ht.ne' (by norm_num), ← mul_assoc 4 2,
      show (4 : ℝ) * 2 = 8 by norm_num]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]) (by positivity))

end MatrixAction
end OAI.NumberTheory.Transcendence.Schanuel
