module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Peel
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.HasPrimitives

/-! Hadamard log derivative identity. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open Complex Metric Filter Set
open scoped Topology

lemma anchored {U : Set ℂ} (ho : IsOpen U) (hp : IsPreconnected U)
    {L g : ℂ → ℂ} {b : ℂ} (hb : b ∈ U)
    (h0 : exp (L b) = g b)
    (hl : ∀ z ∈ U, HasDerivAt L (logDeriv g z) z)
    (hg : ∀ z ∈ U, DifferentiableAt ℂ g z)
    (hn : ∀ z ∈ U, g z ≠ 0) {z} (hz : z ∈ U) : exp (L z) = g z := by
  have hd (w) (hw : w ∈ U) : HasDerivAt (fun w ↦ exp (L w) / g w) 0 w := by
    refine ((hl w hw).cexp.div (hg w hw).hasDerivAt (hn w hw)).congr_deriv ?_
    rw [logDeriv_apply, mul_assoc, div_mul_cancel₀ _ (hn w hw), sub_self, zero_div]
  have h := ho.is_const_of_deriv_eq_zero hp
    (fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw ↦ (hd w hw).deriv)
    hz hb
  rw [h0, div_self (hn b hb)] at h
  exact (div_eq_one_iff_eq (hn z hz)).mp h

private lemma slope {R M : ℝ} (hr : 0 < R) (hm : 0 < M)
    {g : ℂ → ℂ} (h0 : g 0 = 1) (hd : Differentiable ℂ g)
    (hn : ∀ z ∈ ball 0 R, g z ≠ 0)
    (hb : ∀ z ∈ ball 0 R, ‖g z‖ ≤ Real.exp M)
    {z : ℂ} (hz : ‖z‖ < R/4) :
    ‖logDeriv g z - logDeriv g 0‖ ≤
      (2 * (4*M/(R/4))) / (R/4) * ‖z‖ := by
  have hd' : DifferentiableOn ℂ (logDeriv g) (ball 0 R) :=
    hd.deriv.differentiableOn.div hd.differentiableOn hn
  obtain ⟨L,h0L,hl⟩ := hd'.isExactOn_ball.with_val_at 0 0
  have hdL : DifferentiableOn ℂ L (ball 0 R) :=
    fun w hw ↦ (hl w hw).differentiableAt.differentiableWithinAt
  have hmL : MapsTo L (ball 0 R) {x | x.re ≤ M} := by
    intro w hw
    have he := anchored isOpen_ball (convex_ball _ _).isPreconnected (mem_ball_self hr)
      (by simp [h0L,h0]) hl (fun w _ ↦ hd w) hn hw
    exact Real.exp_le_exp.mp (by rw [← norm_exp, he]; exact hb w hw)
  have hbL {w : ℂ} (hw : ‖w‖ < R/2) : ‖L w‖ ≤ 2*M := by
    refine (borelCaratheodory_zero hm hdL hmL hr
      (mem_ball_zero_iff.mpr (by cash)) h0L).trans ?_
    rw [div_le_iff₀ (by cash)]
    cash
  have hb' {w : ℂ} (hw : ‖w‖ < R/4) : ‖logDeriv g w‖ ≤ 4*M/(R/4) := by
    have hs {x} (hx : x ∈ ball w (R/4)) : ‖x‖ < R/2 := by
      rw [mem_ball, dist_eq_norm] at hx
      cash [norm_sub_norm_le x w]
    rw [← (hl w (mem_ball_zero_iff.mpr (by cash))).deriv]
    refine norm_deriv_le_div_of_mapsTo_ball (hdL.mono ?_) ?_ (by positivity)
    · exact fun x hx ↦ mem_ball_zero_iff.mpr (by cash [hs hx])
    · intro x hx
      rw [mem_closedBall, dist_eq_norm]
      cash [norm_sub_le (L x) (L w), hbL (hs hx), hbL (w := w) (by cash)]
  rw [← dist_eq_norm, ← dist_zero_right z]
  refine dist_le_div_mul_dist_of_mapsTo_ball
    (hd'.mono (ball_subset_ball (by cash))) ?_ (mem_ball_zero_iff.mpr hz)
  intro w hw
  rw [mem_closedBall, dist_eq_norm, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hb' (mem_ball_zero_iff.mp hw)) (hb' (by simp; cash)))

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

lemma Residual.xi_pitch {S : Finset (Spectrum K)} {g : ℂ → ℂ} (h : Residual S g)
    {s : ℂ} (hz : xi K s ≠ 0) :
    logDeriv (xi K) s = (∑ w ∈ S, 1/(s - w.z)) + logDeriv g s := by
  have hx (t) : xi K t = ((∏ w ∈ S, w.sheet t) * g t) * pole K := by
    rw [← h.factor, normxi, div_mul_cancel₀ _ (pole_ne K)]
  have hg : Jet g (logDeriv g s) s := by
    rw [logDeriv_apply]
    refine Jet.of_deriv (h.hd s).hasDerivAt (fun e ↦ hz ?_)
    rw [hx, e, mul_zero, zero_mul]
  have hs (w : Spectrum K) : Jet w.sheet (1/(s - w.z)) s := by
    have hn : s ≠ w.z := fun e ↦ hz (e ▸ w.root)
    have he : 1/(s - w.z) = (1 / -w.z) / w.sheet s := by
      rw [Spectrum.sheet, div_div_div_cancel_right₀ (neg_ne_zero.mpr w.ne)]
    rw [he]
    exact Jet.of_deriv (w.sheet_diff _) (w.sheet_nz hn)
  have hp (T : Finset (Spectrum K)) : Jet (fun t ↦ ∏ w ∈ T, w.sheet t)
      (∑ w ∈ T, 1/(s - w.z)) s := by
    induction T using Finset.induction_on with
    | empty => simp; exact Jet.const _ one_ne_zero
    | @insert w T hw ih =>
      simp only [Finset.sum_insert hw, Finset.prod_insert hw]
      exact (hs w).mul ih
  have hj := ((hp S).mul hg).mul (Jet.const _ (pole_ne K))
  rw [add_zero] at hj
  exact (hj.congr (Eventually.of_forall hx)).logDeriv_eq

lemma summable_geo {r : ℝ} (hr : 0 ≤ r) (hlt : r < 1) :
    Summable (fun n : ℕ ↦ (n+1 : ℝ)*r^n) := by
  have h : ‖r‖ < 1 := by cash
  simpa [add_mul] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 h).add (summable_geometric_of_lt_one hr hlt)

private lemma residual_diff {g : ℕ → ℂ → ℂ}
    (hg : ∀ j, Residual (packet K j) (g j)) (s : ℂ) :
    Tendsto (fun j ↦ logDeriv (g j) s - logDeriv (g j) 0) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := peel_bound K
  refine squeeze_zero_norm' ?_
    ((summable_geo (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
      (128*C*‖s‖)).tendsto_atTop_zero
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_gt_atTop (4*‖s‖))] with j hj
  have hb := (h _ _ _ (fun _ hw ↦ mem_packet.mp hw) (hg j)).2
  refine (slope (by positivity) (by cash [one_le_bill j])
    (hg j).zero (hg j).hd
    (fun z hz ↦ (hg j).nz _ (mem_ball_zero_iff.mp hz).le)
    (fun z hz ↦ hb _ (mem_ball_zero_iff.mp hz).le) (by cash)).trans (le_of_eq ?_)
  rw [bill, inv_pow]
  field_simp
  ring

def Spectrum.fraction (w : Spectrum K) (s : ℂ) :=
  (1/(s-w.z) - 1/(1-s-w.z))/2

variable (K)

lemma pitch_symm (s : ℂ) : logDeriv (xi K) (1-s) = -logDeriv (xi K) s := by
  have h := (xi_entire K (1-s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_sub 1)
  simp only [Function.comp_def, xi_symm] at h
  rw [logDeriv_apply, logDeriv_apply, h.deriv, xi_symm]
  ring

lemma partial_limit {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun j ↦ ∑ w ∈ packet K j, w.fraction s) atTop (𝓝 (formGrad K s)) := by
  choose g hg using fun j ↦ peel (packet K j)
  have h := (tendsto_const_nhds (x := formGrad K s)).sub
    (((residual_diff hg s).sub (residual_diff hg (1-s))).div_const 2)
  rw [sub_zero, zero_div, sub_zero] at h
  refine h.congr fun j ↦ ?_
  have jet := xi_jet K hs
  simp only [Spectrum.fraction, ← Finset.sum_div, Finset.sum_sub_distrib, sub_sub_sub_cancel_right]
  rw [eq_sub_of_add_eq ((hg j).xi_pitch jet.nz).symm,
    eq_sub_of_add_eq ((hg j).xi_pitch ((xi_symm K _).trans_ne jet.nz)).symm, pitch_symm, jet.logDeriv_eq]
  ring

end OAI.NumberTheory.RankCircuits.Zeta
