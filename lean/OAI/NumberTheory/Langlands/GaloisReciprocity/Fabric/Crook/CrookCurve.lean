module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Crook
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
import OAI.Probability.Langlands.CallConvolution

/-!
# The crook in a local chamber via independent displacement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Crook

open MeasureTheory.Langlands Probability.Langlands

open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} {v : R.Place} (e : v.Eval) {A B : R.Bundle}
  (x : v.Lat A) (y : v.Lat B)

open _root_.MeasureTheory

def curve (u : ℝ) : ℝ := -e.value (x ⊔ BT.shift 0 (-u))

variable (a : A.rank = 1) (b : B.rank = 1)
include a

private theorem curve_eq :
    curve e x = fun t => t - callPayoff (e.disp 0 x) (0 - t) := by
  ext t
  rw [zero_sub, e.call_disp,inf_comm,curve]
  have h := e.value_modular x (BT.shift 0 (-t))
  rw [e.value_shift,e.value_zero,a] at h
  linarith only [h]

private theorem curve_concave : ConcaveOn ℝ Set.univ (curve e x) := by
  rw [curve_eq e x a]
  apply concaveOn_id (convex_univ) |>.sub
  have hf := convexOn_callPayoff (e.integrable_disp 0 x)
  refine ⟨convex_univ, fun u _ t _ c d hc hd h => ?_⟩
  beta_reduce
  rw [show 0-(c • u + d • t) = c • (0-u) + d • (0-t) by simp only [smul_eq_mul]; ring]
  exact hf.2 (Set.mem_univ _) (Set.mem_univ _) hc hd h

private theorem curve_lip (u t : ℝ) : curve e x u ≤ curve e x t + |u-t| := by
  have h : x ⊔ BT.shift 0 (-t) ≤ BT.shift (x ⊔ BT.shift 0 (-u)) |u-t| := by
    rw [shift_sup,shift_shift]
    exact sup_le_sup (le_shift x (abs_nonneg _))
      (shift_mono_right 0 (by linarith only [le_abs_self (u-t)]))
  have k := e.value_mono h
  rw [e.value_shift,a] at k
  unfold curve
  linarith only [k]

private theorem curve_adds [EvalSimplex] :
    AddsTo (e.disp y 0) (curve e x) (-e.value (x.tensor 0 ⊔ (0 : v.Lat A).tensor y)) := by
  have hi : AddsTo (e.disp y 0) id (-e.value y) :=
    ⟨e.integrable_disp _ _, (e.integral_disp _ _).trans (by rw [e.value_zero,zero_sub])⟩
  have hc : AddsTo (e.disp y 0) (fun t => callPayoff (e.disp 0 x) (0 - t))
      (callPayoff (e.disp ((0 : v.Lat A).tensor y) (x.tensor 0)) 0) := by
    rw [e.disp_tensor]
    exact ⟨integrable_callPayoff_sub (e.integrable_disp ..) (e.integrable_disp ..) _,
      (callPayoff_conv (e.integrable_disp ..) (e.integrable_disp ..) _).symm⟩
  rw [curve_eq e x a]
  convert hi.sub hc using 1
  · rfl
  rw [e.call_disp,BT.shift_zero,inf_comm]
  have h := e.value_modular (x.tensor 0) ((0 : v.Lat A).tensor y)
  rw [e.value_tensor 0 y,e.value_zero,a] at h
  linarith only [h]

include b

theorem latent [EvalSimplex] {p : ℝ} (hx : x ∈ Set.Icc (BT.shift 0 (-p)) 0)
    (hy : y ∈ Set.Icc (BT.shift 0 (-p)) 0) (t : ℝ) :
    Crook p (-e.value x) (-e.value y)
      (-e.value (x.tensor 0 ⊔ (0 : v.Lat A).tensor y))
      (curve e x (p/2)) t (curve e x t) := by
  have : IsProbabilityMeasure (e.disp y 0) := ⟨by
    rw [← ofReal_measureReal (measure_ne_top _ _), e.disp_univ,b,ENNReal.ofReal_one]⟩
  refine of_curve (curve_concave e x a) ?_ ?_ ?_ ?_
    (curve_lip e x a _ _) ?_ ?_ (curve_adds e x y a)
  · rw [curve_eq e x a]
    exact continuous_id.sub ((continuous_callPayoff (e.integrable_disp ..)).comp
      (continuous_const.sub continuous_id))
  · rw [curve,neg_zero,BT.shift_zero,sup_eq_right.mpr hx.2,e.value_zero,neg_zero]
  · rw [curve,sup_eq_left.mpr hx.1]
  · have l := e.value_mono hy.1
    have u := e.value_mono hy.2
    rw [e.value_shift,b,e.value_zero] at l
    rw [e.value_zero] at u
    exact ⟨neg_nonneg.mpr u,by linarith only [l]⟩
  · exact (e.ae_disp_nonneg _ _ hy.2).and (e.ae_disp_le _ _ (le_shift_iff.mpr hy.1))
  · exact ⟨e.integrable_disp _ _, (e.integral_disp _ _).trans (by rw [e.value_zero,zero_sub])⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Crook
