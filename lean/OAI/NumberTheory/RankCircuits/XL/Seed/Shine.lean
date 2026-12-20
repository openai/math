module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Mirror

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

/-! Exponential bound after meromorphic cancellation. -/
open Complex Filter Topology Metric Set

private def cap (M : ℝ) (g : ℂ → ℂ) := ∀ z : ℂ, ‖z‖ = 16 → ‖g z‖ ≤ Real.exp M
variable {M : ℝ} {f g : ℂ → ℂ}

private lemma soft (h : cap M g) (d : Differentiable ℂ g) {z : ℂ}
    (hz : ‖z‖ < 16) : ‖g z‖ ≤ Real.exp M := by
  apply norm_le_of_forall_mem_frontier_norm_le isBounded_ball d.diffContOnCl _
    (subset_closure (mem_ball_zero_iff.mpr hz))
  rw [frontier_ball _ (by norm_num)]
  exact fun _ e ↦ h _ (mem_sphere_zero_iff_norm.mp e)

private lemma shine (d : Differentiable ℂ g) (cg : cap M g) (cfg : cap M (f * g))
    (lo : Real.exp (-M) ≤ ‖g 0‖) :
    ∃ b : ℂ → ℂ, Differentiable ℂ b ∧ cap M b ∧ cap M (f*b) ∧
      Real.exp (-M) ≤ ‖b 0‖ ∧ ∀ z ∈ ball 0 4, b z ≠ 0 := by
  by_contra nope
  have it (n : ℕ) : ∃ b : ℂ → ℂ, Differentiable ℂ b ∧ cap M b ∧ cap M (f*b) ∧
      2 ^ n * Real.exp (-M) ≤ ‖b 0‖ := by
    induction n with
    | zero => exact ⟨g,d,cg,cfg,by simpa using lo⟩
    | succ n ih =>
      obtain ⟨b,p,c,e,l⟩ := ih
      have hh : ¬ ∀ z ∈ ball 0 4, b z ≠ 0 := fun h ↦ nope ⟨b,p,c,e,
        (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by norm_num))).trans l,h⟩
      simp only [not_forall,mem_ball_zero_iff,not_not,ne_eq] at hh
      obtain ⟨z,hz,eq⟩ := hh
      let k x := 8 * dslope b z x
      have en (x) : ‖x-z‖ * ‖k x‖ = 8 * ‖b x‖ := by
        rw [← norm_mul,show (x-z)*k x = 8 * ((x-z) • dslope b z x) by
          rw [smul_eq_mul,mul_left_comm _ (8:ℂ)],
          sub_smul_dslope,eq,sub_zero,norm_mul]; norm_num
      have boundary (x) (hx : ‖x‖ = 16) : ‖k x‖ ≤ ‖b x‖ := by
        have : 8 ≤ ‖x-z‖ := by linarith [norm_sub_norm_le x z]
        nlinarith [en x,norm_nonneg (k x)]
      refine ⟨k,(differentiable_const _).mul (differentiableOn_univ.mp
        ((differentiableOn_dslope univ_mem).mpr p.differentiableOn)),
        fun x hx ↦ (boundary x hx).trans (c x hx),fun x hx ↦ le_trans ?_ (e x hx),?_⟩
      · rw [Pi.mul_apply,Pi.mul_apply,norm_mul,norm_mul (f x)]
        exact mul_le_mul_of_nonneg_left (boundary x hx) (norm_nonneg _)
      · have en0 := en 0
        rw [zero_sub,norm_neg] at en0
        rw [pow_succ]
        linarith [mul_le_mul_of_nonneg_right hz.le (norm_nonneg (k 0))]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Real.exp M / Real.exp (-M))
    (by norm_num : (1:ℝ) < 2)
  obtain ⟨b,p,c,_,l⟩ := it n
  exact hn.not_ge ((le_div_iff₀ (Real.exp_pos _)).mpr (l.trans (soft c p (by simp))))

-- Log estimate; cf. Partial in Analytic.Zeta.
private lemma radiance (df : Differentiable ℂ f) (dg : Differentiable ℂ g) (hm : 0 < M)
    (cg : cap M g) (cfg : cap M (f * g)) (lo : Real.exp (-M) ≤ ‖g 0‖)
    {z : ℂ} (hz : ‖z‖ ≤ 2) : ‖f z‖ ≤ Real.exp (6*M) := by
  obtain ⟨b,d,c,e,l,ne⟩ := shine dg cg cfg lo
  have dd : DifferentiableOn ℂ (logDeriv b) (ball 0 4) :=
    d.deriv.differentiableOn.div d.differentiableOn ne
  obtain ⟨L,h0,dL⟩ := dd.isExactOn_ball.with_val_at 0 0
  have ddL : DifferentiableOn ℂ L (ball 0 4) :=
    fun w hw ↦ (dL w hw).differentiableAt.differentiableWithinAt
  have cd (w) (hw : w ∈ ball 0 4) : HasDerivAt (fun x ↦ exp (L x) / b x) 0 w := by
    refine ((dL w hw).cexp.div (d w).hasDerivAt (ne w hw)).congr_deriv ?_
    rw [logDeriv_apply,mul_assoc,div_mul_cancel₀ _ (ne w hw),sub_self,zero_div]
  have zero : (0:ℂ) ∈ ball 0 4 := mem_ball_self (by norm_num)
  have lower (w) (hw : w ∈ ball 0 4) : Real.exp ((L w).re - M) ≤ ‖b w‖ := by
    have eq := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun x hx ↦ (cd x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (cd x hx).deriv)
      hw zero
    rw [h0,exp_zero,div_eq_div_iff (ne w hw) (ne _ zero),one_mul] at eq
    rw [sub_eq_add_neg,Real.exp_add,← eq,norm_mul,norm_exp]
    gcongr
  have re : MapsTo L (ball 0 4) {x|x.re ≤ 2*M} := by
    intro w hw
    change _ ≤ 2*M
    linarith [Real.exp_le_exp.mp ((lower w hw).trans (soft c d
      ((mem_ball_zero_iff.mp hw).trans (by norm_num))))]
  have hz' : z ∈ ball 0 4 := mem_ball_zero_iff.mpr (by linarith)
  have bound : ‖L z‖ ≤ 4*M := by
    refine (borelCaratheodory_zero (by positivity) ddL re (by norm_num) hz' h0).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left hz hm.le]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (ne z hz'))
  rw [← norm_mul]
  exact (soft e (df.mul d) (z := z) (by linarith)).trans (le_trans
    (by rw [← Real.exp_add,Real.exp_le_exp]; linarith [abs_le.mp (abs_re_le_norm (L z)) |>.1])
    (mul_le_mul_of_nonneg_left (lower z hz') (Real.exp_pos _).le))

lemma glows (df : Differentiable ℂ f) (dg : Differentiable ℂ g)
    (hf : Rises (f * g)) (hg : Rises g) (ag : Anchor g) :
    ∃ C : ℝ, ∀ s : ℂ, s.re ∈ Icc (-(1/2)) (3/2) →
      ‖f s‖ ≤ Real.exp (C*(1+|s.im|)) := by
  obtain ⟨B,hB,b⟩ := hf.pos (-20) 20
  obtain ⟨D,hD,d⟩ := hg.pos (-20) 20
  obtain ⟨A,a⟩ := ag
  let K := B+D+|A|
  have k : 0 < K := by unfold K; positivity
  have BK : B ≤ K := by unfold K; linarith [abs_nonneg A]
  have DK : D ≤ K := by unfold K; linarith [abs_nonneg A]
  have AK : -A ≤ K := by unfold K; linarith [neg_le_abs A]
  refine ⟨6*K*20,?_⟩
  rintro s ⟨sl,sr⟩
  let w : ℂ := ⟨3/2,s.im⟩
  have wr : w.re = 3/2 := rfl
  have wn : ‖w‖ ≤ 3/2 + |s.im| := by
    exact (norm_le_abs_re_add_abs_im w).trans (by rw [wr,abs_of_pos (by norm_num)])
  let M := K * (20 * (1+|s.im|))
  have showCap {B : ℝ} {h : ℂ → ℂ} (ble : B ≤ K)
      (bound : ∀ z : ℂ, -20 ≤ z.re → z.re ≤ 20 → ‖h z‖ ≤ ramp B z) :
      cap M (fun z ↦ h (w+z)) := by
    intro z hz
    obtain ⟨l,r⟩ := abs_le.mp (abs_re_le_norm z)
    refine (bound _ (by rw [add_re,wr]; linarith) (by rw [add_re,wr]; linarith)).trans
      ((ramp_le ble _).trans (Real.exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg s.im,norm_add_le w z]) k.le
  have shift : Differentiable ℂ (fun z ↦ w+z) := by fun_prop
  rw [show 6*K*20*(1+|s.im|) = 6*M by unfold M; ring,
    show f s = f (w+(s-w)) by congr 1; ring]
  refine radiance (f := fun z ↦ f (w+z)) (df.comp shift) (dg.comp shift)
    (by unfold M; positivity) (showCap DK d) (showCap BK b) ?_ ?_
  · rw [Function.comp_apply,add_zero]
    refine le_trans (Real.exp_le_exp.mpr (neg_le.mp ?_)) (a w wr)
    rw [← neg_mul]
    exact (mul_le_mul_of_nonneg_right AK (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg s.im]) k.le)
  · apply (norm_le_abs_re_add_abs_im _).trans
    rw [sub_re,wr,abs_of_nonpos (sub_nonpos.mpr sr),sub_im,show w.im = s.im from rfl,sub_self,abs_zero]
    linarith

/-! Sliding across a strip with integrable boundaries. -/
open MeasureTheory

def rail (x y : ℝ) := (x:ℂ) + y * I
@[simp] lemma rail_re (x y) : (rail x y).re = x := by simp [rail]
@[simp] lemma rail_im (x y) : (rail x y).im = y := by simp [rail]
@[fun_prop] lemma rail_cont (x) : Continuous (rail x) := by unfold rail; fun_prop

variable {a b : ℝ}

private lemma drift (df : Differentiable ℂ f)
    (ia : Integrable (fun y ↦ f (rail a y))) (ib : Integrable (fun y ↦ f (rail b y)))
    (lim : ∀ u : ℝ → ℝ, Tendsto (fun t ↦ |u t|) atTop atTop →
      Tendsto (fun t ↦ ∫ x in a..b, f (rail x (u t))) atTop (𝓝 0)) :
    (∫ y, f (rail b y)) = ∫ y, f (rail a y) := by
  have L := ((lim _ (tendsto_abs_atBot_atTop.comp tendsto_neg_atTop_atBot)).sub
    (lim id tendsto_abs_atTop_atTop)).add
      ((intervalIntegral_tendsto_integral ib tendsto_neg_atTop_atBot tendsto_id).const_smul I)
  rw [sub_self,zero_add] at L
  apply smul_right_injective ℂ I_ne_zero
  exact tendsto_nhds_unique (L.congr (fun t ↦ sub_eq_zero.mp
    (integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a,-t⟩ ⟨b,t⟩ df.differentiableOn)))
    ((intervalIntegral_tendsto_integral ia tendsto_neg_atTop_atBot tendsto_id).const_smul I)

lemma slide (ab : a ≤ b) (df : Differentiable ℂ f)
    (ia : Integrable (fun y ↦ f (rail a y))) (ib : Integrable (fun y ↦ f (rail b y)))
    {C D : ℝ} (bound : ∀ z : ℂ, z.re ∈ Icc a b → ‖f z‖ ≤ Real.exp (D+C*|z.im|)) :
    (∫ y, f (rail b y)) = ∫ y, f (rail a y) := by
  let k (d : ℝ) (z : ℂ) := exp (d*((z-a)*(z-b))) * f z
  have dk (d) : Differentiable ℂ (k d) := by unfold k; fun_prop
  have me (d x) : AEStronglyMeasurable (fun y ↦ k d (rail x y)) volume :=
    ((dk d).continuous.comp (rail_cont _)).aestronglyMeasurable
  have bk {d} (hd : 0 < d) {x} (hx : x ∈ Icc a b) (y) :
      ‖k d (rail x y)‖ ≤ Real.exp (-d*y^2)*‖f (rail x y)‖ := by
    unfold k; rw [norm_mul,norm_exp]
    gcongr
    simp
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr hx.1) (sub_nonpos.mpr hx.2))]
  have dom {d} (hd : 0 < d) {x} (hx : x ∈ Icc a b) (y) :
      ‖k d (rail x y)‖ ≤ ‖f (rail x y)‖ :=
    (bk hd hx y).trans (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (sq_nonneg _))))
  have lim {x} (hx : x ∈ Icc a b) (ix : Integrable (fun y ↦ f (rail x y))) :
      Tendsto (fun d ↦ ∫ y, k d (rail x y)) (𝓝[>] 0) (𝓝 (∫ y, f (rail x y))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall (me · x))
      (mem_of_superset self_mem_nhdsWithin (fun d hd ↦ ae_of_all _ (dom hd hx))) ix.norm
        (ae_of_all _ (fun y ↦ ?_))
    have ct : Continuous (fun d ↦ k d (rail x y)) := by unfold k; fun_prop
    simpa [ContinuousWithinAt,k] using ct.continuousWithinAt (s := Ioi 0) (x := 0)
  have la : a ∈ Icc a b := ⟨le_rfl,ab⟩
  have rb : b ∈ Icc a b := ⟨ab,le_rfl⟩
  refine tendsto_nhds_unique ((lim rb ib).congr' ?_) (lim la ia)
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  refine drift (dk d) (ia.mono (me _ _) (ae_of_all _ (dom hd la)))
    (ib.mono (me _ _) (ae_of_all _ (dom hd rb))) (fun u hu ↦ ?_)
  have g : Tendsto (fun t ↦ D - |u t|) atTop atBot := tendsto_atBot.2 fun p ↦
    (hu.eventually (eventually_ge_atTop (D-p))).mono (fun _ h ↦ sub_le_comm.mp h)
  have h := (Real.tendsto_exp_atBot.comp g).mul_const |b-a|
  rw [zero_mul] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [hu.eventually (eventually_ge_atTop ((C+1)/d))] with t ht
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le ab]
  intro x hx
  have hx' : x ∈ Icc a b := Ioc_subset_Icc_self hx
  refine (bk hd hx' _).trans ((mul_le_mul_of_nonneg_left (bound _ (by rw [rail_re]; exact hx'))
    (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,rail_im,Function.comp_apply,Real.exp_le_exp,← sq_abs]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp ht) (abs_nonneg (u t))]

/-! Integrability of the completion on the right edge. -/
open scoped Real

private lemma fall {s : ℂ} (hs : s.re = 3/2) :
    ‖Gamma s‖ ≤ 8 * Real.exp (-|s.im|) := by
  have a : ‖s-1‖ ≤ 2 * Real.exp (|s.im|/2) := by
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [sub_re,sub_im,one_re,one_im,sub_zero,hs,abs_of_pos (by norm_num)]
    linarith [Real.add_one_le_exp (|s.im|/2)]
  have c : Real.exp (3*|s.im|)/2 ≤ Real.cosh (π*s.im) := by
    rw [← Real.cosh_abs,abs_mul,abs_of_pos Real.pi_pos,Real.cosh_eq]
    gcongr
    exact ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg _))).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le))
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),gamma_line hs,← mul_div_assoc,
    div_le_iff₀ (Real.cosh_pos _)]
  calc
    _ ≤ (2 * Real.exp (|s.im| / 2))^2 * 4 := by gcongr; exact Real.pi_lt_four.le
    _ ≤ (8 * Real.exp (-|s.im|))^2 * (Real.exp (3*|s.im|)/2) := by
      rw [mul_pow,sq (Real.exp _),← Real.exp_add,add_halves,mul_pow,sq (Real.exp _),
        ← Real.exp_add,← mul_div_assoc,mul_assoc ((8:ℝ)^2),← Real.exp_add]
      rw [show -|s.im| + -|s.im| + 3 * |s.im| = |s.im| by ring]
      linarith [Real.exp_pos |s.im|]
    _ ≤ _ := by gcongr

lemma falls (E : Echo) (N : ℚ) :
    Integrable (fun y ↦ completed E 1 N (rail (3/2) y)) := by
  have ct : Continuous (fun y ↦ completed E 1 N (rail (3/2) y)) := continuous_iff_continuousAt.mpr
    (fun _ ↦ (diff_completed _ _ _ (by rw [rail_re]; norm_num)).continuousAt.comp
      (rail_cont _).continuousAt)
  have u : Integrable (fun y : ℝ ↦ Real.exp (-|y|)) := by
    rw [← integrableOn_univ,← show Iic (0:ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi]
    exact ((integrableOn_exp_Iic 0).congr_fun
      (fun y h ↦ by rw [abs_of_nonpos h,neg_neg]) measurableSet_Iic).union
      ((integrableOn_exp_neg_Ioi 0).congr_fun (fun y h ↦ by rw [abs_of_pos h]) measurableSet_Ioi)
  obtain ⟨c,hc,b⟩ := (-E).L_lower (by norm_num : (1:ℝ) < 3/2)
  refine ((((u.const_mul 8).const_mul (Real.exp (3/2*(-Real.log (2*π))))).const_mul
      (Real.exp (3/2*(Real.log N/2)))).mul_const c⁻¹).mono' ct.aestronglyMeasurable
      (ae_of_all _ (fun y ↦ ?_))
  rw [completed,scale,zpow_one,diskGamma,norm_mul,norm_mul,norm_mul,norm_wave,norm_wave,rail_re]
  gcongr
  · simpa using fall (rail_re (3/2) y)
  · rw [le_inv_comm₀ (norm_pos_iff.mpr (E.L_ne _)) hc,← norm_inv,
      ← Echo.L_neg _ (by rw [rail_re]; norm_num)]
    exact b _ (rail_re _ _).ge
