module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Elementary estimates on smooth germs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Warp

open Set Filter Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → X}

lemma lip (h : ContDiffAt ℝ 2 f 0) :
    ∃ K > 0, ∀ᶠ z : X × X in 𝓝 (0,0), ‖f z.1 - f z.2‖ ≤ K * ‖z.1 - z.2‖ := by
  obtain ⟨K,U,hU,r⟩ := (h.of_le (show 1 ≤ (2 : WithTop ℕ∞) by decide)).exists_lipschitzOnWith
  refine ⟨K + 1, by positivity, ?_⟩
  filter_upwards [prod_mem_nhds hU hU] with z hz
  have p := r.dist_le_mul z.1 hz.1 z.2 hz.2
  rw [dist_eq_norm,dist_eq_norm] at p
  linarith [norm_nonneg (z.1-z.2)]

lemma secant (h : ContDiffAt ℝ 2 f 0) :
    ∃ K > 0, ∃ r > 0, ∀ s, s < r → ∀ x y, ‖x‖ ≤ s → ‖y‖ ≤ s →
    ‖f y - f x - fderiv ℝ f 0 (y-x)‖ ≤ K * s * ‖y-x‖ := by
  obtain ⟨K,U,hU,e⟩ := (h.fderiv_right (m := 1) (by decide)).exists_lipschitzOnWith
  obtain ⟨r,hr,q⟩ := Metric.eventually_nhds_iff.mp
    ((h.eventually (by decide)).and (eventually_mem_set.mpr hU))
  refine ⟨K+1,by positivity,r,hr,?_⟩
  intro s hs x y hx hy
  apply (convex_closedBall (0 : X) s).norm_image_sub_le_of_norm_fderiv_le'
  · exact fun z hz => (q (hz.trans_lt hs)).1.differentiableAt (by decide)
  · intro z hz
    rw [← dist_eq_norm]
    exact (e.dist_le_mul z (q (hz.trans_lt hs)).2 0 (mem_of_mem_nhds hU)).trans
      (mul_le_mul (by linarith) hz dist_nonneg (by positivity))
  · simpa using hx
  · simpa using hy

lemma square (h : ContDiffAt ℝ 2 f 0) (h0 : f 0 = 0) :
    ∃ K > 0, ∀ᶠ x in 𝓝 0, ‖f x - fderiv ℝ f 0 x‖ ≤ K * ‖x‖ ^ 2 := by
  obtain ⟨K,p,r,q,e⟩ := secant h
  refine ⟨K,p,Metric.eventually_nhds_iff.mpr ⟨r,q,fun {x} hx => ?_⟩⟩
  simpa [h0,mul_assoc,pow_two] using
    e ‖x‖ (by simpa using hx) 0 x (by simp) le_rfl

lemma defect (h : ContDiffAt ℝ 2 f 0) (h0 : f 0 = 0) :
    ∃ B > 0, ∀ᶠ z : X × X in 𝓝 (0,0),
      ‖f (z.1 + z.2) - (f z.1 + f z.2)‖ ≤ B * ‖z.1‖ * ‖z.2‖ := by
  obtain ⟨K,p,r,q,e⟩ := secant h
  have g (x y : X) (hx : x ∈ Metric.ball 0 (r/2)) (hy : ‖y‖ ≤ ‖x‖) :
      ‖f (x+y) - (f x + f y)‖ ≤ 4*K * ‖x‖ * ‖y‖ := by
    rw [Metric.mem_ball, dist_zero_right] at hx
    have s : 2*‖x‖ < r := by linarith
    have u : ‖x‖ ≤ 2*‖x‖ := by linarith [norm_nonneg x]
    have a := e _ s x (x+y) u (by linarith [norm_add_le x y])
    have b := e _ s 0 y (by rw [norm_zero]; positivity) (hy.trans u)
    rw [add_sub_cancel_left] at a
    rw [sub_zero,h0,sub_zero] at b
    rw [← sub_sub, ← sub_sub_sub_cancel_right (f (x+y) - f x) (f y) (fderiv ℝ f 0 y)]
    exact (norm_sub_le ..).trans ((add_le_add a b).trans (le_of_eq (by ring)))
  have v := Metric.ball_mem_nhds (0 : X) (half_pos q)
  refine ⟨4*K, by positivity, ?_⟩
  filter_upwards [prod_mem_nhds v v] with z hz
  rcases le_total ‖z.2‖ ‖z.1‖ with e|e
  · exact g _ _ hz.1 e
  · rw [add_comm,add_comm (f z.1), mul_right_comm (4*K)]
    exact g _ _ hz.2 e

end OAI.NumberTheory.Langlands.LatticeModifications.Warp
