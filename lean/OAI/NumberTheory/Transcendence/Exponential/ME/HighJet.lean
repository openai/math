module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Growth
public import OAI.NumberTheory.Transcendence.Exponential.ME.JetOrder
import OAI.NumberTheory.Transcendence.Exponential.ME.JetGrowth

/-! # Estimates at the high neighbor

Here we use the depth hypothesis: it gives smallness on an analytic
disk of fixed radius about the high point. By Cauchy the leading
Taylor jet is then correspondingly small.

We also prepare transferring a vanishing statement throughout
the orbit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

local notation "ω" => 2 * π * I

open PowerSeries

def sizeBound (n : ℕ) := (n : ℝ)^29

namespace Seed

variable {θ : ℂ} (S : Seed θ) {n : ℕ}

def high (hn : 0 < n) : Point := S.base.step (Hecke.high hn)
def highFrame (hn : 0 < n) := S.frame (Hecke.high hn)
def highState (hn : 0 < n) := S.state n (S.highTuple hn)

lemma high_state (hn : 0 < n) :
    (S.high hn).state (S.highFrame hn) = S.highState hn := S.step_state _

lemma high_s_ne (hn : 0 < n) : (S.high hn).s ≠ 0 :=
  Point.step_ne S.hs _

lemma high_im (hn : 0 < n) : n ≤ (S.high hn).z.im := by
  rw [high, Point.step_z, im_high]
  exact le_mul_of_one_le_right (by positivity) S.tall.le

structure Good {n : ℕ} (hn : 0 < n) : Prop where
  two : (2 : ℝ) ≤ n
  h4 : E₄ (S.high hn).z ≠ 0
  h6 : E₆ (S.high hn).z ≠ 0
  scale : ‖(S.high hn).s‖ ≤ sizeBound n
  bound (σ : ℂ ≃ₐ[ℚ] ℂ) : ((S.highState hn).map σ).Bound (sizeBound n)

lemma eventually_good : ∀ᶠ n in atTop, ∀ hn : 0 < n, S.Good hn := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (eventually_comap.mp good_atIm)
  filter_upwards [eventually_nat 2, eventually_nat a, S.base.step_growth, S.state_growth]
    with n h2 han hs hb hn
  have he := ha _ (han.trans (S.high_im hn)) _ rfl
  exact ⟨h2, he.1, he.2.1, (hs _).trans
    (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 29)), hb _⟩

variable {S} {hn : 0 < n}

lemma Good.size (h : S.Good hn) : 2 ≤ sizeBound n :=
  h.two.trans (le_self_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans h.two) (by decide))

lemma Good.bound' (h : S.Good hn) : (S.highState hn).Bound (sizeBound n) :=
  h.bound 1

def V (S : Seed θ) (Z : ℕ) : ℝ :=
  sizeBound (2 * Z^40) * ‖S.x‖ + ‖ω‖ * ‖θ‖

open Metric

private lemma disk_im (h : S.Good hn) {z : ℂ}
    (hz : z ∈ closedBall ((S.high hn).z : ℂ) 1) : (n : ℝ) / 2 ≤ z.im := by
  have ht : (S.high hn).z.im - z.im ≤ 1 := by
    rw [← coe_im, ← sub_im]
    exact (im_le_norm _).trans (by rwa [← dist_eq_norm, dist_comm])
  linarith [S.high_im hn, h.two]

private lemma disk_frame (h : S.Good hn) {Z : ℕ} (hn' : n ≤ 2 * Z^40) (z : ℍ)
    (hz : ‖(z : ℂ) - (S.high hn).z‖ ≤ 1) :
    ‖xFn (S.highFrame hn) z‖ ≤ S.V Z := by
  have he : xFn (S.highFrame hn) z =
      (S.high hn).s * S.x + ω * ((z : ℂ) - (S.high hn).z) * θ := by
    rw [high, ← S.frame_x, highFrame, xFn, xFn, S.frame_snd]
    ring
  rw [he, V]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul]
  gcongr
  · refine h.scale.trans ?_
    unfold sizeBound
    gcongr
  · exact mul_le_of_le_one_right (norm_nonneg _) hz

section

variable (h : S.Good hn) {p : Param} {Q : p.ArrayCoeff}
    (hd : p.Deep 1 (S.V p.1) θ Q) {r : ℕ} (hr : r < p.tests)

include h hd hr

private lemma taylor_bound (hl : p.depth ≤ n) (hu : n ≤ 2 * p.depth) (l : ℕ) :
    ‖coeff l (taylorSeries ((S.high hn).z : ℂ) (testFn Q r (S.highFrame hn) ∘ ofComplex))‖ ≤
      Real.exp (-((p.1:ℝ)^43 * p.k)) := by
  have pos {z : ℂ} (hz : z ∈ closedBall ((S.high hn).z : ℂ) 1) : 0 < z.im :=
    lt_of_lt_of_le (by positivity) (disk_im h hz)
  refine (norm_coeff_taylorSeries_le (C₀ := Real.exp (-((p.1:ℝ)^43 * p.k)))
    one_pos ?_ ?_ l).trans (by simp)
  · refine DifferentiableOn.diffContOnCl fun z hz => DifferentiableAt.differentiableWithinAt ?_
    exact (an (holo_testFn _ _ _) ⟨z, pos (closure_ball_subset_closedBall hz)⟩).differentiableAt
  intro z hz
  have hz' := sphere_subset_closedBall hz
  rw [Function.comp_apply, testFn_apply, highFrame, S.frame_snd]
  apply hd.small _ hr
  · rw [norm_q, Real.exp_le_exp, ofComplex_apply_of_im_pos (pos hz')]
    have : (p.depth : ℝ) ≤ (n : ℝ) := by exact_mod_cast hl
    nlinarith [disk_im h hz', Real.two_le_pi, pos hz']
  · exact disk_frame h hu _ (by rw [ofComplex_apply_of_im_pos (pos hz'), ← dist_eq_norm]; exact hz')

lemma jet_small (hl : p.depth ≤ n) (hu : n ≤ 2 * p.depth) (l : ℕ)
    (ho : l ≤ ord (S.high hn).z (testFn Q r (S.highFrame hn))) :
    ‖coeff l ((S.highState hn).testSeries Q r)‖ ≤
      Real.exp (-((p.1:ℝ)^43 * p.k)) * sizeBound n ^ (4*l+22*(p.k+p.d)) := by
  have hm : 1 ≤ sizeBound n := le_trans (by norm_num) h.size
  have hw : 1 ≤ ‖ω‖ := by simp [abs_of_pos Real.pi_pos]; linarith [Real.two_le_pi]
  have ha := h.bound'.a
  rw [← high_state] at ha
  have ht : ‖2 * (S.high hn).s^2 * (S.high hn).A / (ω)‖ ≤ sizeBound n ^ 4 := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    refine (div_le_self (by positivity) hw).trans ?_
    rw [pow_succ _ 3, pow_succ' _ 2]
    gcongr
    · exact h.size
    · exact h.scale
    · exact ha
  rw [← high_state, coeff_jet (S.high_s_ne hn) h.h4 _ _ _ _ ho, norm_mul, mul_comm]
  refine mul_le_mul (taylor_bound h hd hr hl hu l) ?_ (norm_nonneg _) (by positivity)
  rw [norm_mul, mul_comm, norm_pow, norm_pow, pow_add (sizeBound n), pow_mul (sizeBound n) 4]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht _)
    ((pow_le_pow_left₀ (norm_nonneg _) h.scale _).trans (pow_le_pow_right₀ hm (by omega)))
    (by positivity) (by positivity)

lemma jet_bound (l : ℕ) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ‖σ (coeff l ((S.highState hn).testSeries Q r))‖ ≤
      Real.exp ((p.1:ℝ)^2 * p.k) * sizeBound n ^ (4*l+22*(p.k+p.d)) := by
  rw [FrameState.map_coeff_testSeries]
  exact FrameState.test_bound h.size (h.bound σ) Q r l (Real.exp_pos _).le
    (hd.coefficients r hr)

end

variable {k d L : ℕ}

lemma high_order_iff (h : S.Good hn) (Q : ArrayCoeff k d L) (r N : ℕ) :
    N ≤ ord (S.high hn).z (testFn Q r (S.highFrame hn)) ↔
      ∀ i < N, coeff i ((S.highState hn).testSeries Q r) = 0 := by
  rw [ord_iff_jet (S.high_s_ne hn) h.h4, high_state]

lemma orbit_regular (h : S.Good hn) {g : Hecke n} (hg : S.base.tup g ∈ S.orbit hn) :
    E₄ (S.base.step g).z ≠ 0 ∧ E₆ (S.base.step g).z ≠ 0 := by
  obtain ⟨σ, -, he⟩ := S.mem_orbit.mp hg
  have transfer (i) (hne : S.highTuple hn i ≠ 0) : S.base.tup g i ≠ 0 := by
    rw [← he]
    exact (map_ne_zero σ).mpr hne
  exact ⟨right_ne_zero_of_mul (show (S.base.step g).A ≠ 0 from transfer 0
      (mul_ne_zero (pow_ne_zero _ (S.high_s_ne hn)) h.h4)),
    right_ne_zero_of_mul (show (S.base.step g).B ≠ 0 from transfer 1
      (mul_ne_zero (pow_ne_zero _ (S.high_s_ne hn)) h.h6))⟩

lemma orbit_order (h : S.Good hn) {g : Hecke n} (hg : S.base.tup g ∈ S.orbit hn)
    (Q : ArrayCoeff k d L) (r N : ℕ)
    (ho : N ≤ ord (S.high hn).z (testFn Q r (S.highFrame hn))) :
    N ≤ ord (S.base.step g).z (testFn Q r (S.frame g)) := by
  rw [high_order_iff h, highState] at ho
  obtain ⟨σ, hσ, he⟩ := S.mem_orbit.mp hg
  rw [ord_iff_jet (Point.step_ne S.hs g) (orbit_regular h hg).1, step_state,
    ← he, ← S.map_state _ _ hσ]
  intro i hi
  rw [← FrameState.map_coeff_testSeries, ho i hi, map_zero]

end Seed
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
