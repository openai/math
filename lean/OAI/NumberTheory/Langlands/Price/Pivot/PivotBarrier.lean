module

public import OAI.NumberTheory.Langlands.Price.Vertical
import OAI.NumberTheory.Langlands.Price.VelocityMax
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Transmitting a pivot improvement
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Price.Pivot

open Set Filter Metric Topology
open Complex (I)

variable {C : TriCat.{0}} {P : ℂ → Price C} {j k : ℝ} {z : ℂ}

private def B (z : ℂ) := 2*z - 32*z^3

private lemma imB (z : ℂ) : (B z).im = z.im * (2-96*z.re^2+32*z.im^2) := by
  simp [B,show 3 = (2:ℕ)+1 by rfl,pow_succ]
  ring

private def region (ε : ℝ) : Set ℂ :=
  closedBall 0 (1/2) ∩ (Complex.im ⁻¹' Icc ε (1/4))

private lemma compact (ε : ℝ) : IsCompact (region ε) :=
  (isCompact_closedBall ..).inter_right (isClosed_Icc.preimage Complex.continuous_im)

private lemma upperB {ε : ℝ} (e : 0 < ε) (i : z ∈ region ε) :
    (B z).im ≤ 4*z.im := by
  have q := e.trans_le i.2.1
  rw [imB,mul_comm 4]
  apply mul_le_mul_of_nonneg_left _ q.le
  nlinarith only [sq_nonneg z.re,
    pow_le_pow_left₀ q.le i.2.2 2]

private lemma edge {ε : ℝ} (e : 0 < ε) (i : z ∈ frontier (region ε)) :
    (B z).im ≤ 4*ε ∨ (z.im = 1/4 ∧ (B z).im ≤ 1) := by
  have m := (compact ε).isClosed.frontier_subset i
  have u := upperB e m
  rcases m.2.1.eq_or_lt with y|l
  · left; rwa [y]
  rcases m.2.2.eq_or_lt with y|r
  · right; exact ⟨y,by linarith⟩
  left
  have n : 1/2 ≤ ‖z‖ := by
    by_contra! h
    exact i.2 (mem_interior_iff_mem_nhds.mpr
      (inter_mem (closedBall_mem_nhds_of_mem (by simpa using h))
        (Complex.continuous_im.continuousAt (Icc_mem_nhds l r))))
  have q := e.trans l
  have s := pow_le_pow_left₀ (by norm_num) n 2
  rw [Complex.sq_norm,Complex.normSq_apply] at s
  rw [imB]
  exact (mul_nonpos_of_nonneg_of_nonpos q.le
    (by nlinarith only [s,pow_le_pow_left₀ q.le r.le 2])).trans (by positivity)

public lemma barrier (h : Pivot P 1 j) (g : ∀ w : ℂ, 0 < w.im → Germ P w)
    (nn : 0 ≤ k)
    (top : ∀ w : ℂ, w.im = 1/4 → ‖w‖ ≤ 1/2 → ∀ v ∈ velocities P w,
      (w^2 * v).im ≤ j * w.im - k)
    (hz : 0 < z.im) (small : ‖z‖ ≤ 1/16) :
    ∀ v ∈ velocities P z, (z^2 * v).im ≤ (j-k)*z.im := by
  let ε := z.im/16
  have e : 0 < ε := by unfold ε; positivity
  let a (w : ℂ) := j*w - k*(B w - (4*ε:ℝ)*I)
  let b (w : ℂ) := -(w^2)
  have db : Differentiable ℂ b := by unfold b; fun_prop
  have da : Differentiable ℂ a := by unfold a B; fun_prop
  have u (w v : ℂ) :
      0 ≤ (a w + b w * v).im ↔ (w^2 * v).im ≤ j*w.im - k*((B w).im - 4*ε) := by
    unfold a b
    rw [neg_mul,Complex.add_im,Complex.neg_im,← sub_eq_add_neg,sub_nonneg]
    simp

  have bd w (i : w ∈ frontier (region ε)) (v) (hv : v ∈ velocities P w) :
      0 ≤ (a w + b w * v).im := by
    rw [u]
    have m := (compact ε).isClosed.frontier_subset i
    have n : ‖w‖ ≤ 1/2 := by simpa using m.1
    rcases edge e i with l|⟨r,l⟩
    · exact (h (e.trans_le m.2.1) w rfl (by linarith) v hv).trans
        (by linarith [mul_nonpos_of_nonneg_of_nonpos nn (sub_nonpos.mpr l)])
    · exact (top w r n v hv).trans (sub_le_sub le_rfl
        (mul_le_of_le_one_right nn (by linarith)))
  have m : z ∈ region ε :=
    ⟨by rw [mem_closedBall,dist_zero_right]; linarith, by unfold ε; linarith,
      by linarith [Complex.im_le_norm z]⟩
  intro v hv
  refine ((u z v).mp (velocity_principle (compact ε) (fun w i => g w (e.trans_le i.2.1))
    da db bd z m v hv)).trans ?_
  rw [sub_mul]
  refine sub_le_sub le_rfl (mul_le_mul_of_nonneg_left ?_ nn)
  rw [imB]
  have n := pow_le_pow_left₀ (norm_nonneg _) small 2
  rw [Complex.sq_norm,Complex.normSq_apply] at n
  unfold ε
  linarith only [mul_le_mul_of_nonneg_left n hz.le, mul_nonneg hz.le (sq_nonneg z.im), hz]

end OAI.NumberTheory.Langlands.Price.Pivot
