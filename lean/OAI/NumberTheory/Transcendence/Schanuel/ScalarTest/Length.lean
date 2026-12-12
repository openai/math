module

public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Estimates
import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.MomentBound
import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Shear
import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.SignedLength

/-!
# Length lower bounds on a broad band
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter DigitPhase
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

namespace ScalarTest

def Broad (M : DigitScale ι) (L : ι → ℕ) : Prop :=
  ∀ᶠ i in M.U, slots (M.r i) ≤ L i

variable {L : ι → ℕ}

theorem broad (h : ∀ᶠ i in M.U, M.k i ≤ 2 ^ L i) : Broad M L :=
  h.mono fun _ hi => slots_le (M.k_pos _) hi

theorem broad_N (M : DigitScale ι) : Broad M M.N := by
  apply broad
  filter_upwards [M.deep 1] with i hi
  exact (show M.k i ≤ M.N i by simpa using hi).trans (by exact_mod_cast (Nat.lt_two_pow_self).le)

theorem eval_sqrt_mul {f : ι → ℝ} (hf : M.Negligible f) :
    M.eval (fun i => √(M.r i) * f i) = 0 := by
  rw [Scale.eval_eq_zero_iff]
  refine hf.tendsto.congr' (.of_forall fun i => ?_)
  dsimp only
  rw [← mul_assoc]
  congr 1
  nth_rw 2 [← Real.sq_sqrt (M.nonneg i)]
  rw [sq, mul_assoc, ← Real.sqrt_mul (M.nonneg i), DigitScale.weight_mul_r,
    Real.sqrt_one, mul_one]

theorem eval_absorb {x y c : ι → ℝ} (b : ℝ) (hc : M.Negligible c)
    (h : ∀ᶠ i in M.U, x i ≤ y i + b + √(M.r i) * c i) :
    M.eval x ≤ M.eval y := by
  refine (M.eval_mono h).trans_eq ?_
  rw [Scale.eval_add, eval_sqrt_mul hc, Scale.eval_add, DigitScale.eval_const, add_zero, add_zero]

variable [StateSpace.Facts] {W : ScalarTest M} {s : Bool}
  {x : StateFamily M.toScaledFamily (fun i => Line (L i))}

theorem Wave.length (h : W.Wave x (fun _ => color s)) (hL : Broad M L)
    (hx : x.Caps 0 1) : 1 ≤ x.length := by
  rw [← M.eval_r]
  apply eval_absorb 10 (h.negligible.add (negligible_const M 10))
  filter_upwards [hL,hx] with i hL hx
  exact ((W.actionFamily i).peel.color_gain hL s hx.lower).length

theorem Wave.sq (h : W.Wave x (fun _ => color s)) (hL : Broad M L)
    (hx : x.Caps 0 1) : 1 ≤ x.sq (StateFamily.anchor _ _ 0) := by
  rw [← M.eval_r]
  apply eval_absorb 0 (((h.negligible.add (negligible_const M 10)).add (negligible_const M 4)).const_mul 2)
  filter_upwards [hL,hx] with i hL hx
  rw [add_zero]
  exact ((W.actionFamily i).peel.color_gain hL s hx.lower).dist_sq

theorem double_length (hL : Broad M L) (hx : x.Caps 0 1)
    (h : W.Wave x (fun _ => color true)) (g : W.Wave x (fun _ => color false)) :
    2 ≤ x.length := by
  rw [← mul_one (2 : RealGerm M.U), ← M.eval_r, ← map_ofNat (algebraMap ℝ _) 2,
    ← Scale.eval_const_mul]
  apply eval_absorb 20 (((h.negligible.add g.negligible).add (negligible_const M 2)).const_mul 2)
  filter_upwards [hL,hx] with i hL hx
  exact (W.actionFamily i).double_length hL hx.lower

theorem edge_length [MatrixAction.LocalBound] (hL : Broad M L) (hx : x.Caps 0 1)
    {β : ℝ} (hb : β ∈ Set.Icc (0:ℝ) 1)
    {t : ι → ℂ} (ht : ∀ᶠ i in M.U, Real.exp (-(M.k i ^ β)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ 1)
    (h : W.Wave x (fun i => t i • color s)) :
    algebraMap ℝ (RealGerm M.U) ((1 - β) / 2) ≤ x.length := by
  rw [← mul_one (algebraMap ℝ (RealGerm M.U) _), ← M.eval_r, ← Scale.eval_const_mul]
  apply eval_absorb 10 (h.negligible.add (negligible_const M 42))
  filter_upwards [hL, hx, ht] with i hL hx ht
  let T := W.actionFamily i
  have hm : T.ShearBound :=
    fun _ _ hy => MatrixAction.LocalBound.soft _ (by norm_num) (by norm_num) (StateSpace.Lower.switchable hy)
  have hz := (Real.exp_pos _).trans_le ht.1
  have hp : T.pay (x i) ((‖t i‖ : ℂ) • color s) ≤ T.pay (x i) (t i • color s) := by
    rw [← div_mul_cancel₀ (‖t i‖:ℂ) (norm_pos_iff.mp hz), mul_smul]
    apply T.pay_unit
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz.le, div_self hz.ne']
  refine ((T.peel.gold hm hL hb ht.1 ht.2 s hx.lower).mono (add_le_add hp le_rfl)).length.trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (mul_le_of_le_one_left (M.r_pos i).le (by linarith [hb.1])))
    (add_nonneg (MatrixAction.pay_nonneg ..) (by norm_num)))

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
