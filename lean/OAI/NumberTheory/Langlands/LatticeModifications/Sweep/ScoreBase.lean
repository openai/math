module

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.MvPolynomial

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Gear
import OAI.NumberTheory.Langlands.Price.Compare

/-!
# Balance at the origin
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Peak Lab Filter Topology


lemma aperture_zero : Tendsto (fun a : ℚ => (a:ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun a : ℚ => (a:ℝ)) := by fun_prop
  simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

lemma panel_zero (p : Bivar) (c : ℂ) :
    Tendsto (fun a : ℚ => ev p a (c*a)) (𝓝[>] 0) (𝓝 (ev p 0 0)) := by
  refine ((p.continuous_eval).tendsto _).comp (f := fun a : ℚ => fun i : Bool =>
    if i then c*a else (a:ℂ)) ?_
  have t : Tendsto (fun a : ℚ => (a:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using aperture_zero.ofReal
  rw [tendsto_pi_nhds]
  rintro (_|_)
  · exact t
  · simpa using t.const_mul c

variable {s : Score} {K : Key} {inp : ℂ → Fare} {d : ℕ} {X : Dial}

lemma balance_zero {η : ℝ} (nn : 0 ≤ η) (ok : K.OK) (h : s.OK K inp η)
    {v : X.C.Obj} (spin : X.Spins d)
    (hin : ∀ z : ℍ, inp z = (X.price z).fare v) :
    ‖ev s.X 0 0 - ev s.Y 0 0‖ ≤ η * (X.price I).mass v := by
  let w (a : ℚ) := origin K a 0 I
  have slow : Tendsto (fun a : ℚ => orbit d I (w a)) (𝓝[>] 0) (𝓝 0) := by
    unfold orbit
    simp only [show ∀ a, (w a).im = I.im from fun a => K.im_source a 0 I,
      show ∀ a, (w a:ℂ) = _ from fun a => show (w a:ℂ) = K.source a 0 I from rfl]
    simpa [Key.source] using ((aperture_zero.const_mul K.C).ofReal.norm.const_mul
      (Price.brody d))
  have rt : Tendsto (fun a : ℚ => (a:ℝ)^K.γ) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow ok.pos.ne'] using
      aperture_zero.rpow_const (Or.inr ok.pos.le)
  have rate := ((((rt.const_mul (K.bound 1)).const_add 1).const_mul η).mul
    (slow.rexp.mul_const ((X.price I).mass v)))
  simp only [Real.exp_zero, mul_zero, add_zero, mul_one, one_mul] at rate


  apply le_of_tendsto_of_tendsto
    ((panel_zero s.X 0).sub (panel_zero s.Y 0)).norm rate
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℚ) < 1 by norm_num)] with a ha
  have e := h.balance a 0 ha.1 ha.2
  simp only [Rat.cast_zero] at e
  rw [show K.source a 0 Complex.I = w a from rfl, hin] at e
  rw [zero_mul]
  refine e.trans (mul_le_mul_of_nonneg_left ((spin I (w a)).mass _) ?_)
  have b := ok.one_le 1
  have : 0 < (a:ℝ) := by exact_mod_cast ha.1
  positivity

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
