module

import Mathlib.Analysis.Normed.Group.Tannery
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.ThetaSpec
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Form
import OAI.NumberTheory.Transcendence.MixedTate.Jets.ThetaAtlas
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Finite theta theorem and extension property

For extension at punctures: on the logarithmic cover take the vector
of theta coordinates. It has polynomial growth on high half-planes
by Schwarz and Gaussian bounds. To produce a vector representing
the same projective point but single-valued and bounded, multiply
by a converging factor and sum translates.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaSpace

open Filter Topology Matrix
open scoped Matrix.Norms.Elementwise

variable {g : ℕ}

open Complex (I)
open scoped ComplexConjugate

def disc (u v : ℂ) := (u-v)/(u-conj v)

lemma gap (u v : ℂ) : ‖u-conj v‖^2 - ‖u-v‖^2 = 4 * u.im * v.im := by
  simp [Complex.sq_norm, Complex.normSq_apply]; ring

variable {u v z : ℂ}

lemma den (hu : 0 < u.im) (hv : 0 < v.im) : u-conj v ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

lemma disc_lt (hu : 0 < u.im) (hv : 0 < v.im) : ‖disc u v‖ < 1 := by
  rw [disc, norm_div, div_lt_one (norm_pos_iff.mpr (den hu hv))]
  exact lt_of_pow_lt_pow_left₀ _ (norm_nonneg _) (sub_pos.mp (by rw [gap]; positivity))

lemma Ipos : 0 < I.im := by simp

lemma schwarz (f : ℂ → ℂ) (h : ∀ z : ℂ, 0 < z.im → 0 < (f z).im ∧ AnalyticAt ℂ f z)
    (hz : 0 < z.im) :
    ‖disc (f z) (f I)‖ ≤ ‖disc z I‖ := by
  let d := Metric.ball (0:ℂ) 1
  let t w : ℂ := I * (1 + w) / (1 - w)
  have hd {w} (hw : w ∈ d) : 1 - w ≠ 0 :=
    sub_ne_zero.mpr (by rintro rfl; simp [d] at hw)
  have hp {w} (hw : w ∈ d) : 0 < (t w).im := by
    simp [t, Complex.div_im]
    apply div_lt_div_of_pos_right _ (Complex.normSq_pos.mpr (hd hw))
    have := pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw) (by decide : 2 ≠ 0)
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    linarith
  have hw := disc_lt hz Ipos
  have he : t (disc z I) = z := by
    apply (div_eq_iff (hd (mem_ball_zero_iff.mpr hw))).mpr
    unfold disc
    have hn := den hz Ipos
    field_simp
    simp; ring
  suffices ‖disc (f (t (disc z I))) (f I)‖ ≤ ‖disc z I‖ by rwa [he] at this
  refine Complex.norm_le_norm_of_mapsTo_ball (f := fun w => disc (f (t w)) (f I))
    (fun w hw => ?_) (fun w hw => ?_) (by simp [disc,t]) hw
  · have ht : AnalyticAt ℂ t w := (analyticAt_const.mul (analyticAt_const.add analyticAt_id)).div
      (analyticAt_const.sub analyticAt_id) (hd hw)
    have hf := (h _ (hp hw)).2.comp ht
    exact ((hf.sub analyticAt_const).div (hf.sub analyticAt_const)
      (den (h _ (hp hw)).1 (h _ Ipos).1)).differentiableAt.differentiableWithinAt
  · exact mem_closedBall_zero_iff.mpr (disc_lt (h _ (hp hw)).1 (h _ Ipos).1).le

lemma lower (f : ℂ → ℂ) (h : ∀ z : ℂ, 0 < z.im → 0 < (f z).im ∧ AnalyticAt ℂ f z)
    (hz : 1 < z.im) :
    (f I).im ≤ ‖z + I‖^2 * (f z).im := by
  have hp : 0 < z.im := by linarith
  have hl := pow_le_pow_left₀ (norm_nonneg _) (schwarz f h hp) 2
  have hu := (h _ hp).1
  have hv := (h _ Ipos).1
  have hx : (f I).im ≤ ‖f z - conj (f I)‖ := by
    refine le_trans ?_ (Complex.im_le_norm _)
    simp; exact hu.le
  rw [disc,disc,norm_div,norm_div,div_pow,div_pow,div_le_div_iff₀
    (pow_pos (hv.trans_le hx) _) (pow_pos (norm_pos_iff.mpr (den hp Ipos)) _)] at hl
  apply le_of_mul_le_mul_right _ hv
  calc
    _ ≤ ‖f z - conj (f I)‖^2 := by simpa [sq] using pow_le_pow_left₀ hv.le hx 2
    _ ≤ z.im * ‖f z - conj (f I)‖^2 := le_mul_of_one_le_left (sq_nonneg _) hz.le
    _ ≤ _ := by
      rw [show z+I = z-conj I by simp]
      have hg := gap z I
      rw [Complex.I_im] at hg
      linear_combination
        hl / 4 + ‖z-conj I‖^2 / 4 * gap (f z) (f I) - ‖f z - conj (f I)‖^2 / 4 * hg

lemma large_denom (hz : 1 < z.im) : 1 ≤ ‖z+I‖ := by
  refine le_trans ?_ (Complex.im_le_norm _)
  simp; linarith

lemma curve_control (τ : ℂ → Mat g)
    (h : ∀ z : ℂ, 0 < z.im → IsSiegel (τ z) ∧ AnalyticAt ℂ τ z) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z : ℂ, 1 < z.im → Control (K * ‖z+I‖^2) (τ z) := by
  obtain ⟨K,hK⟩ := exists_control (h _ Ipos).1
  refine ⟨K,hK.le,fun z hz => ⟨(h _ (by linarith)).1,
    one_le_mul_of_one_le_of_one_le hK.le (one_le_pow₀ (large_denom hz)),fun x => ?_⟩⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [mul_assoc]
  refine (hK.bound x).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hK.le))
  let φ : Mat g →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun A => (Complex.ofReal ∘ x) ⬝ᵥ A *ᵥ (Complex.ofReal ∘ x)
      map_add' := by intros; simp [add_mulVec]
      map_smul' := by intros; simp [smul_mulVec] }
  have he (A : Mat g) : qv (Y A) x = (φ A).im := by
    change _ = ((Complex.ofReal ∘ x) ⬝ᵥ A *ᵥ (Complex.ofReal ∘ x)).im
    simp [qv,Y,dotProduct,mulVec,Complex.im_sum]
  rw [he, he]
  exact lower (fun z => φ (τ z)) (fun w hw => ⟨by rw [← he]; exact qv_pos (h _ hw).1.2 hx,
    (φ.analyticAt _).comp (h _ hw).2⟩) hz

open Analytic AlgebraicGeometry.PSpace
open Function.Periodic

section

variable {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ}

structure Decays (f : ℂ → ι → ℂ) : Prop where
  an (z : ℂ) : 1 < z.im → AnalyticAt ℂ f z
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 < z.im → ‖f z‖ ≤ C / ‖z+I‖^2

def average (f : ℂ → ι → ℂ) (z : ℂ) := ∑' n : ℤ, f (z+n)

omit [Fintype ι] in
lemma periodic (f : ℂ → ι → ℂ) : Function.Periodic (average f) 1 := by
  intro z
  simpa [average, ← add_assoc] using (Equiv.addLeft (1:ℤ)).tsum_eq (fun n => f (z+n))

lemma Decays.majorant (h : Decays f) (R : ℝ) :
    ∃ u : ℤ → ℝ, Summable u ∧ ∀ z : ℂ, 1 < z.im → |z.re| < R → ∀ n : ℤ, ‖f (z+n)‖ ≤ u n := by
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨_, summable_int.mul_left (C * (3 + 2 * R^2)), fun z hz hr n => ?_⟩
  have hn : 1 < (z+n).im := by simpa
  refine (hb _ hn).trans ?_
  have hh := large_denom hn
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  have hj := one_le_pow₀ (n := 2) hh
  have hx : (z.re + n)^2 ≤ ‖z+n+I‖^2 := by
    simpa using sq_le_sq.mpr ((Complex.abs_re_le_norm (z+n+I)).trans (le_abs_self _))
  nlinarith [sq_nonneg (2*z.re + n), sq_nonneg R,
    sq_le_sq.mpr (hr.le.trans (le_abs_self _))]

lemma Decays.normal (h : Decays f) (hz : 1 < z.im) :
    NormalSeriesAt (fun (n : ℤ) (w : ℂ) => f (w+n)) z := by
  obtain ⟨R,hR⟩ := exists_gt |z.re|
  obtain ⟨u,hu,hb⟩ := h.majorant R
  refine ⟨u,hu,?_⟩
  filter_upwards [(Complex.continuous_im.tendsto z).eventually (lt_mem_nhds hz),
    (Complex.continuous_re.abs.tendsto z).eventually (gt_mem_nhds hR)] with w hw hr n
  exact ⟨((h.an _ (by simpa using hw : 1 < (w+n).im)).comp (f := fun w : ℂ => w+n)
    (analyticAt_id.add analyticAt_const)).differentiableAt, hb w hw hr n⟩

lemma Decays.avg_bound (h : Decays f) :
    ∃ C, ∀ z : ℂ, 1 < z.im → ‖average f z‖ ≤ C := by
  obtain ⟨u,hu,hb⟩ := h.majorant 1
  refine ⟨∑' n, u n, fun z hz => ?_⟩
  rw [← (periodic f).sub_zsmul_eq ⌊z.re⌋]
  let w := z - ⌊z.re⌋ • (1:ℂ)
  have hw : 1 < w.im := by simpa [w] using hz
  have hr : |w.re| < 1 := by simpa [w, abs_of_nonneg (Int.fract_nonneg z.re)] using Int.fract_lt_one z.re
  exact (norm_tsum_le_tsum_norm (h.normal hw).summable.norm).trans
    ((h.normal hw).summable.norm.tsum_le_tsum (hb w hw hr) hu)

def twist (f : ℂ → ι → ℂ) (m : ℕ) (z : ℂ) : ι → ℂ :=
  ((3*I)/(z+I))^m • f z

lemma Decays.twisted (h : Decays f) (m : ℕ) : Decays (twist f m) where
  an z hz := ((analyticAt_const.div (analyticAt_id.add analyticAt_const)
    (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (large_denom hz)))).pow m).smul (h.an z hz)
  bound := by
    obtain ⟨C,hC,hb⟩ := h.bound
    refine ⟨3^m*C, by positivity, fun z hz => ?_⟩
    rw [ThetaSpace.twist, norm_smul, norm_pow, norm_div, mul_div_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity)
      ((div_le_self (norm_nonneg _) (large_denom hz)).trans (by norm_num)) _)
      (hb _ hz) (norm_nonneg _) (by positivity)

lemma twist_limit (h : Decays f) :
    Tendsto (fun m => average (twist f m) (2*I)) atTop (𝓝 (f (2*I))) := by
  let z := 2*I
  let r (n : ℤ) := (3*I)/(z+n+I)
  have h0 : r 0 = 1 := by
    unfold r z
    push_cast
    rw [show 2*I+0+I = 3*I by ring, div_self (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
  have hr (n) (hn : n ≠ 0) : ‖r n‖ < 1 := by
    have h2 : ‖3*I‖ < ‖z+n+I‖ := by
      apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
      simp [z, Complex.sq_norm, Complex.normSq_apply]
      nlinarith [show 0 < (n:ℝ)^2 by positivity]
    rw [show r n = _ / _ from rfl, norm_div]
    exact (div_lt_one ((norm_nonneg _).trans_lt h2)).mpr h2
  rw [show f (2*I) = ∑' n : ℤ, if n = 0 then f z else 0 by simp [z]]
  refine tendsto_tsum_of_dominated_convergence (h.normal (show 1 < z.im by norm_num [z])).summable.norm
    (fun n => ?_) (.of_forall fun m n => ?_)
  · change Tendsto (fun m => r n ^ m • f (z+n)) _ _
    split
    next hn => subst n; simp [h0]
    next hn =>
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hr n hn)).smul_const (f (z+n))
  · change ‖r n ^ m • f (z+n)‖ ≤ _
    have : ‖r n‖ ≤ 1 := if hn : n = 0 then by rw [hn,h0,norm_one] else (hr n hn).le
    rw [norm_smul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) this)

def atQ (f : ℂ → ι → ℂ) (q : ℂ) (i : ι) :=
  cuspFunction 1 (fun z => average f z i) q

omit [Fintype ι] in
lemma atQ_eq (f : ℂ → ι → ℂ) (z : ℂ) :
    atQ f (qParam 1 z) = average f z := by
  ext i
  exact eq_cuspFunction one_ne_zero (by intro t; simp [periodic f t]) _

abbrev cusp := Filter.comap Complex.im atTop

lemma cusp_high : ∀ᶠ z in cusp, 1 < z.im :=
  tendsto_comap.eventually (eventually_gt_atTop _)

lemma Decays.analyticAtQ (h : Decays f) : AnalyticAt ℂ (atQ f) 0 := by
  unfold atQ
  refine .pi fun i => ?_
  let p z := average f z i
  have hp : Function.Periodic p ((1 : ℝ) : ℂ) := by intro z; simp [p,periodic f z]
  have hd : ∀ᶠ z in cusp, DifferentiableAt ℂ p z :=
    cusp_high.mono (fun z hz => differentiableAt_pi.mp (h.normal hz).differentiableAt i)
  have hb : cusp.BoundedAtFilter p := by
    obtain ⟨C,hC⟩ := h.avg_bound
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨C,cusp_high.mono (fun z hz => ?_)⟩
    simpa using (norm_le_pi_norm (average f z) i).trans (hC z hz)
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_nhdsWithin_iff.mp
    (eventually_differentiableAt_cuspFunction_nhds_ne_zero zero_lt_one hp hd)] with q hq
  by_cases hz : q = 0
  · exact hz.symm ▸ differentiableAt_cuspFunction_zero zero_lt_one hp hd hb
  · exact hq hz

lemma Decays.not_zero_atQ (h : Decays f) (hn : average f (2*I) ≠ 0) :
    ¬ ∀ᶠ q in 𝓝 0, atQ f q = 0 := by
  intro he
  have hh : AnalyticOnNhd ℂ (average f) {z | 1 < z.im} :=
    fun _ hz => (h.normal hz).analyticAt
  have hz : ∀ᶠ z in cusp, average f z = 0 := by
    filter_upwards [(qParam_tendsto zero_lt_one).eventually
      (he.filter_mono nhdsWithin_le_nhds)] with z hq
    simpa only [atQ_eq] using hq
  obtain ⟨S,hS,hzero⟩ := hz
  obtain ⟨a,ha⟩ := eventually_atTop.mp hS
  obtain ⟨b,hb⟩ := exists_gt (max a 1)
  have e : ((b:ℂ)*I).im = b := by simp
  apply hn
  refine hh.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_halfSpace_im_gt 1).isPreconnected
    (show 1 < ((b:ℂ)*I).im from e.symm ▸ (lt_of_le_of_lt (le_max_right _ _) hb))
    ?_ (show 1 < (2 * I).im by norm_num)
  exact ((Complex.continuous_im.tendsto _).eventually
    (lt_mem_nhds (by rw [e]; exact (le_max_left _ _).trans_lt hb))).mono fun _ hx =>
      hzero (ha _ hx.le)

lemma qp_shift (z : ℂ) (n : ℤ) : qParam 1 (z+n) = qParam 1 z := by
  simp [qParam, mul_add]
  rw [mul_comm _ (n:ℂ), Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma Decays.avg_rep (h : Decays f) {p : ℂ → CP ι}
    (hp : ∀ z : ℂ, 1 < z.im → Rep (p (qParam 1 z)) (f z)) (hz : 1 < z.im)
    (hn : average f z ≠ 0) :
    Rep (p (qParam 1 z)) (average f z) := by
  let S := Submodule.span ℂ {f z}
  have hi (n : ℤ) : f (z+n) ∈ S := by
    have hr := hp (z+n) (by simpa)
    rw [qp_shift] at hr
    obtain ⟨a,ha⟩ := (hp z hz).exists_unit_smul hr
    exact Submodule.mem_span_singleton.mpr ⟨a,ha⟩
  have ht : average f z ∈ S :=
    S.closed_of_finiteDimensional.mem_of_tendsto (h.normal hz).summable.hasSum
      (.of_forall fun _ => S.sum_mem (fun n _ => hi n))
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ht
  rw [← ha] at hn ⊢
  exact CP.rep_smul (hp z hz) (by rintro rfl; simp at hn)

lemma Decays.extend [Nonempty ι] (h : Decays f) {p : ℂ → CP ι}
    (hp : ∀ z : ℂ, 1 < z.im → Rep (p (qParam 1 z)) (f z)) :
    ∃ x, Tendsto p (𝓝[≠] 0) (𝓝 x) := by
  obtain ⟨m,hm⟩ := ((twist_limit h).eventually (eventually_ne_nhds (CP.rep_ne_zero
    (hp (2*I) (by norm_num))))).exists
  have hd := h.twisted m
  obtain ⟨n,g,hg,h0,he⟩ :=
    hd.analyticAtQ.exists_eventuallyEq_pow_smul_nonzero_iff.mpr (hd.not_zero_atQ hm)
  refine ⟨_,(((CP.regAt_proj (k := .hol) h0).continuousAt.comp hg.continuousAt).tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds,
    (invQParam_tendsto zero_lt_one).eventually cusp_high] with q hq he hn hz
  let z := invQParam 1 q
  have eq := qParam_right_inv (h := 1) one_ne_zero hq
  have ha : Rep (CP.proj (g q)) (average (twist f m) z) := by
    rw [← atQ_eq, eq, he, sub_zero]
    exact CP.rep_smul (CP.rep_proj hn) (pow_ne_zero _ hq)
  refine (ha.unique (hd.avg_rep (p := p) ?_ hz (CP.rep_ne_zero ha))).trans (congrArg p eq)
  intro w hw
  exact CP.rep_smul (hp w hw) (pow_ne_zero _ (div_ne_zero
    (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (norm_pos_iff.mp (zero_lt_one.trans_le (large_denom hw)))))

end

lemma extension [BasisBounds.{0}] (G : Grid g)
    (p : ℂ → CP G.I) (σ : ℂ → Mat g)
    (hs : ∀ z : ℂ, z.re < 0 → IsSiegel (σ z) ∧ AnalyticAt ℂ σ z ∧
      G.map (σ z) = p (Complex.exp z)) :
    ∃ x, Tendsto p (𝓝[≠] 0) (𝓝 x) := by
  let lin (z : ℂ) := 2 * (Real.pi : ℂ) * I * z
  have hl (z : ℂ) (hz : 0 < z.im) : (lin z).re < 0 := by simp [lin]; positivity
  let τ := σ ∘ lin
  have ht (z : ℂ) (hz : 0 < z.im) : IsSiegel (τ z) ∧ AnalyticAt ℂ τ z :=
    ⟨(hs _ (hl _ hz)).1, (hs _ (hl _ hz)).2.1.comp (f := lin)
      (analyticAt_const.mul analyticAt_id)⟩
  obtain ⟨K,hK,hc⟩ := curve_control τ ht
  have hne {z : ℂ} (hz : 1 < z.im) : z+I ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le (large_denom hz))
  let v := fun z => ((z+I)^(2*g+2))⁻¹ • G.val (τ z)
  have ha : Decays v := by
    constructor
    · intro z hz
      have hz' : 0 < z.im := by linarith
      exact (((analyticAt_id.add analyticAt_const).pow _).inv (pow_ne_zero _ (hne hz))).smul
        ((G.an (ht _ hz').1).comp (ht _ hz').2)
    obtain ⟨M,hM,hb⟩ : ∃ M, 0 ≤ M ∧ ∀ i : G.I, charCost i.val ≤ M := by
      exact ⟨_, norm_nonneg (fun i : G.I => charCost i.val), fun i =>
        (le_abs_self _).trans (norm_le_pi_norm (fun i : G.I => charCost i.val) i)⟩
    refine ⟨K^g * M, by positivity, fun z hz => ?_⟩
    have hv : ‖G.val (τ z)‖ ≤ (K * ‖z+I‖^2)^g * M :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i =>
        ((hc _ hz).bounded i.val).trans (mul_le_mul_of_nonneg_left (hb i) (by positivity)))
    have := hne hz
    rw [show v z = _ • _ from rfl, norm_smul, norm_inv, norm_pow]
    refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_
    rw [mul_pow, ← pow_mul, pow_add]
    field_simp
  refine ha.extend (fun z hz => ?_)
  have hz' : 0 < z.im := by linarith
  rw [show p (qParam 1 z) = G.map (τ z) by
    simpa [τ,lin,qParam] using (hs _ (hl _ hz')).2.2.symm]
  exact CP.rep_smul (G.rep (ht _ hz').1) (inv_ne_zero (pow_ne_zero _ (hne hz)))

open MixedTate.Jets

public theorem _root_.OAI.NumberTheory.Transcendence.MixedTate.Jets.FiniteTheta.assemblyStep [BasisBounds.{0}] :
    FiniteTheta where
  system s hs := by
    obtain ⟨G,hG⟩ := grid_exists s hs
    exact ⟨G.I, inferInstance, inferInstance, G.χ, G.blocks,
      fun a h => ⟨⟨a,hG h⟩, rfl⟩, G.rep, G.good_map, G.immersion, G.orbit, G.proper, extension G⟩

end OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaSpace
