module
public import OAI.NumberTheory.RankCircuits.EC.Section

/-!
# The degree-one section
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

namespace Theta

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable (T : Theta)

@[simp] lemma sigma_neg (x) : T.sigma (-x) = -T.sigma x := by
  simp [sigma, theta_neg, expand_bichar]

@[simp] lemma sigma_eq_zero (x) : T.sigma x = 0 ↔ pr x = 0 := by
  simp [sigma, T.sne, theta_zero_iff, T.coord_lat]

@[simp] lemma sigma_zero : T.sigma 0 = 0 := by simp

@[simp] lemma psi_eq_zero (z x) : T.psi z x = 0 ↔ pr x + pr z = 0 := by simp [psi]

@[simp] lemma psi_zero_left (x) : T.psi 0 x = T.sigma x := by simp [psi]

@[simp] lemma psi_zero_right (z) : T.psi z 0 = T.sigma z := by simp [psi]

lemma q_quad_add (x y) :
    T.q (x+y) (x+y) = T.q x x * T.q y y * T.lin x y * T.frame x y := by
  simp only [frame_def,expand_bichar]; mon_eq

lemma lin_def (x y) :
    T.lin x y = Complex.exp (2 * Real.pi * Complex.I * Z.v x * T.coord y) := rfl

lemma q_quad_period {l} (hl : pr l = 0) :
    T.q l l = Complex.exp (Z.v l * T.coord l * (Real.pi * Complex.I)) := by
  change Complex.exp _ * T.gauge (pr l) (pr l) = _
  simp [bar_period hl,Z.area,mul_comm,hl]

lemma sigma_period {l} (hl : pr l = 0) (x) : T.sigma (l+x) = mult l x * T.sigma x := by
  let H : AddSubgroup Z := {
    carrier := {l | pr l = 0 ∧ ∀ x, T.sigma (l+x) = mult l x * T.sigma x}
    zero_mem' := ⟨by simp, by simp⟩
    add_mem' := fun ha hb ↦ ⟨by simp [ha.1,hb.1], fun x ↦ by
      rw [add_assoc, ha.2, hb.2, mult_add_left ha.1 hb.1, mul_assoc]⟩
    neg_mem' := fun {a} ha ↦ ⟨by simp [ha.1], fun x ↦ by
      rw [show -a+x = -(a + -x) by abel, sigma_neg, ha.2]
      simp [mult,expand_bichar]⟩
  }
  have h1 : Z.mk 1 0 ∈ H := by
    have hp : pr (Z.mk 1 0) = 0 := by simpa using period 1 0
    refine ⟨hp, fun y ↦ ?_⟩
    rw [sigma,q_quad_add,frame_period T hp,q_quad_period T hp,map_add,add_comm (T.coord _)]
    simp [mult,eps,turn_one,coord_def,theta_one,lin_def,sigma]; ring
  have h2 : Z.mk 0 1 ∈ H := by
    have hp : pr (Z.mk 0 1) = 0 := by simpa using period 0 1
    refine ⟨hp, fun y ↦ ?_⟩
    rw [sigma,q_quad_add,frame_period T hp,q_quad_period T hp,map_add,add_comm (T.coord _),
      show T.coord (Z.mk 0 1) = T.tau by simp [coord_def], theta_tau]
    simp [mult,eps,turn_one,lin_def,sigma]

    have he : ex (-((T.tau:ℂ)/2) - T.coord y) *
        Complex.exp ((T.tau:ℂ) * (Real.pi * Complex.I)) *
        Complex.exp (2 * Real.pi * Complex.I * T.coord y) = 1 := by
      rw [ex, ←Complex.exp_add, ←Complex.exp_add, ←Complex.exp_zero]
      congr 1; unfold OAI.NumberTheory.Transcendence.tatePeriod; ring
    conv => rhs; rw [← mul_one (_*_ : ℂ), ← he]
    ac_rfl
  have : l ∈ H := by
    obtain ⟨i,j,rfl⟩ := (pr_eq_zero_iff _).mp hl
    rw [show Z.mk i j = i • Z.mk 1 0 + j • Z.mk 0 1 by ext <;> simp]
    exact H.add_mem (H.zsmul_mem h1 _) (H.zsmul_mem h2 _)
  exact this.2 x

lemma trace_sigma (x) :
    T.trace 1 0 T.sigma x = fun t ↦
      T.s * theta T.tau (T.coord x + t/T.s) * T.q x x *
      Complex.exp (2 * Real.pi * Complex.I * Z.v x * (t/T.s)) := by
  funext t
  rw [trace,sigma,q_quad_add,lin_def,map_add,coord_chart_symm,changeAt]
  simp only [Bichar.zero_left,zpow_one]; mon_eq

lemma sec_sigma : T.Sec 1 0 T.sigma where
  per _ hl x := by rw [sigma_period _ hl, zpow_one]
  hol x := by
    rw [Hol, trace_sigma]
    refine ((analyticAt_const.mul ?_).mul analyticAt_const).mul (by fun_prop)
    exact (joint_theta _ _).slice.comp (analyticAt_const.add analyticAt_id.div_const)

lemma sec_psi (z) : T.Sec 1 z (T.psi z) := by
  unfold psi; simpa using T.sec_sigma.translate z

lemma trace_psi (z x) :
    T.trace 1 z (T.psi z) x = fun t ↦ T.trace 1 0 T.sigma (x+z) t * phase z x := by
  unfold psi; simpa using T.trace_translate 1 0 T.sigma z x

lemma deriv_trace_sigma_zero : HasDerivAt (T.trace 1 0 T.sigma 0) 1 0 := by
  rw [trace_sigma]
  have h := (deriv_theta_zero T.tau).comp_of_eq 0
    ((hasDerivAt_id' 0).div_const T.s) (by simp)
  simpa [T.sne, Function.comp_def] using h.const_mul T.s

lemma deriv_trace_sigma_period {l} (hl : pr l = 0) :
    HasDerivAt (T.trace 1 0 T.sigma l) (eps l) 0 := by
  rw [← add_zero l, trace_period _ T.sec_sigma.per hl 0 0]
  simpa using T.deriv_trace_sigma_zero.const_mul (eps l)

lemma deriv_trace_psi_period {z x} (h : pr (x+z) = 0) :
    HasDerivAt (T.trace 1 z (T.psi z) x) (eps (x+z) * phase z x) 0 := by
  rw [trace_psi]
  exact (T.deriv_trace_sigma_period h).mul_const _

lemma psi_swap (z x) : T.psi z x = T.psi x z * phase z x ^ 2 := by
  rw [psi, psi, phase_swap x z, add_comm x z]
  mon_eq

lemma psi_add (z x y) :
    T.psi z (x+y) * phase y x = T.psi (z+y) x * phase z y := by
  rw [psi,psi,show x+y+z=x+(z+y) by abel, phase.add_right, phase.add_left]; ac_rfl

lemma psi_period_left {l} (hl : pr l = 0) (z x) :
    T.psi (l+z) x = mult l z * T.psi z x * phase l x ^ 2 := by
  rw [psi_swap, (T.sec_psi _).per hl, zpow_one, phase.add_left, psi_swap T z]; ring

lemma psi_period {l} (hl : pr l = 0) (z x) :
    T.psi z (l+x) = mult l x * T.psi z x := by rw [(T.sec_psi _).per hl,zpow_one]

lemma lead_of_period {l} (hl : pr l = 0) : T.lead l = eps l := ite_eq_left hl

lemma lead_of_ne {x} (h : pr x ≠ 0) : T.lead x = T.sigma x := ite_eq_right h

@[simp] lemma lead_ne (x) : T.lead x ≠ 0 := by
  by_cases h : pr x = 0
  · rw [lead_of_period T h]; exact eps_ne _
  · simp [T.lead_of_ne h,h]

@[simp] lemma lead_zero : T.lead 0 = 1 := by rw [lead_of_period _ (map_zero _),eps_zero]

lemma lead_period {l} (hl : pr l = 0) (x) :
    T.lead (l+x) = mult l x * T.lead x := by
  by_cases h : pr x = 0
  · rw [lead_of_period T h, lead_of_period T (by simp [hl,h]), eps_add hl h, mult]
    ac_rfl
  · rw [T.lead_of_ne h, T.lead_of_ne (by simp [hl,h]), sigma_period T hl]

lemma period_lead : Period 1 T.lead := fun _ hl x ↦ by rw [lead_period T hl,zpow_one]

end Theta

open Filter Topology

lemma eventually_pr_ne (x : Z) (a : Pt) : ∀ᶠ y in 𝓝[≠] x, pr y ≠ a := by
  rcases ne_or_eq (pr x) a with ne|rfl
  · exact (continuous_pr.continuousAt.eventually_ne ne).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds x (show (0:ℝ) < 1 by norm_num))] with y hy e h
  rw [Metric.mem_ball, dist_eq_norm] at e
  exact e.not_ge (one_le_norm (by simp [h]) (sub_ne_zero.mpr hy))

lemma Theta.eventually_psi_ne (T : Theta) (z x) : ∀ᶠ y in 𝓝[≠] x, T.psi z y ≠ 0 :=
  (eventually_pr_ne x (-pr z)).mono fun y hy h ↦
    hy (eq_neg_of_add_eq_zero_left ((T.psi_eq_zero z y).mp h))

end OAI.NumberTheory.RankCircuits.EC
