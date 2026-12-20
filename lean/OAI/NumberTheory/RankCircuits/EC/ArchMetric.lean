module
public import OAI.NumberTheory.RankCircuits.EC.MetricAt
public import OAI.NumberTheory.RankCircuits.EC.Ratio

/-!
# Archimedean metric
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Model

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable (E : Model)

def archQ (P) := Real.log ‖E.T.gauge P P‖

lemma exp_archQ (P) : Real.exp (E.archQ P) = ‖E.T.gauge P P‖ :=
  Real.exp_log (norm_pos_iff.mpr (E.T.gauge.ne_zero _ _))

lemma archQuad : Quadratic E.archQ := by
  intro P Q
  rw [←Real.exp_eq_exp,Real.exp_add,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,
    Real.exp_nat_mul,Real.exp_add]
  simp only [exp_archQ, ← norm_mul, ← norm_pow]
  congr 1
  simp only [expand_bichar]
  mon_eq

def archD (P : Pt) := ‖E.T.sigma P.up‖ / Real.exp (E.archQ P)

lemma archMetric (z) : ‖E.T.sigma z‖ = E.archD (pr z) * Real.exp (E.archQ (pr z)) := by
  rw [archD,div_mul_cancel₀ _ (Real.exp_pos _).ne']
  exact E.v_sigma_congr (.inf 1) (pr_up _).symm

lemma archD_nonneg (P) : 0 ≤ E.archD P := by unfold archD; positivity

lemma archD_eq_zero (P) : E.archD P = 0 ↔ P = 0 := by simp [archD,pr_up]

lemma archFactor : ∃ f : Z → ℝ, Continuous f ∧ f 0 = 1 ∧ (∀ z, 0 ≤ f z) ∧
    ∀ z, E.archD (pr z) = ‖E.T.chart z‖ * f z := by
  have hs : Continuous (dslope (theta E.T.tau) 0) := by
    rw [←continuousOn_univ, continuousOn_dslope Filter.univ_mem]
    exact ⟨fun x _ ↦ (joint_theta _ _).slice.continuousAt.continuousWithinAt,
      (deriv_theta_zero _).differentiableAt⟩
  refine ⟨fun z ↦ ‖dslope (theta E.T.tau) 0 (E.T.coord z)‖ *
    Real.exp (-(Z.v z * (E.T.coord z).im) * Real.pi), ?_,?_,fun z ↦ by positivity, ?_⟩
  · have hc := E.T.coord.continuous_of_finiteDimensional
    exact ((hs.comp hc).norm).mul (by fun_prop)
  · simp [(deriv_theta_zero _).deriv]
  intro z
  apply mul_right_cancel₀ (Real.exp_pos _).ne'
  rw [←E.archMetric z, Theta.sigma, E.exp_archQ, Theta.chart_def]
  have e : E.T.coord z * dslope (theta E.T.tau) 0 (E.T.coord z) = theta E.T.tau (E.T.coord z) := by
    simpa [theta_zero] using sub_smul_dslope (theta E.T.tau) 0 (E.T.coord z)
  rw [←e]
  change ‖_ * (Complex.exp _ * E.T.gauge _ _)‖ = _
  simp [Complex.norm_exp]
  ring

lemma archContinuous : Continuous E.archD := by
  obtain ⟨f,c,-,-,e⟩ := E.archFactor
  rw [isQuotientMap_pr.continuous_iff]
  exact (E.T.chart.continuous.norm.mul c).congr (fun z ↦ (e z).symm)

private lemma bound_pos {α : Type*} [TopologicalSpace α] {s : Set α}
    {f : α → ℝ} (c : IsCompact s) (hf : Continuous f) (pos : ∀ x ∈ s, 0 < f x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ s, f x ∈ Set.Icc (1 / C) C := by
  obtain ⟨A,a⟩ := c.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B,b⟩ := c.exists_bound_of_continuousOn
    (hf.continuousOn.inv₀ (fun x hx ↦ (pos x hx).ne'))
  simp only [Real.norm_eq_abs,Pi.inv_apply] at a b
  refine ⟨max 1 (max A B),le_max_left ..,fun x hx ↦ ?_⟩
  rw [Set.mem_Icc]
  mist only [pos x hx,a x hx,b x hx]

lemma arch_compare : ∃ A : ℝ, 1 ≤ A ∧ ∀ P,
    E.archD P ≤ A * ‖P‖ ∧ ‖P‖ ≤ A * E.archD P := by
  obtain ⟨f,c,z0,nn,e⟩ := E.archFactor
  obtain ⟨C,one,h⟩ := bound_pos (isCompact_closedBall (0 : Z) (1/2)) c (by
    intro z hz
    apply (nn z).lt_of_ne
    intro eq
    have p := (E.archD_eq_zero _).mp (by rw [e z, ←eq,mul_zero])
    have n := norm_pr (z := z) (by simpa using hz)
    rw [p,norm_zero,eq_comm,norm_eq_zero] at n
    exact zero_ne_one (eq.trans (by simp [n,z0])))
  let A := ‖E.T.chart.toContinuousLinearMap‖
  let B := ‖E.T.chart.symm.toContinuousLinearMap‖
  refine ⟨C * max 1 (max A B),by mist only [one],fun P ↦ ?_⟩
  obtain ⟨l,r⟩ := h P.up (by simpa [Pt.norm_up] using P.norm_le)
  have s := e P.up; rw [pr_up] at s

  have a : ‖E.T.chart P.up‖ ≤ A * ‖P.up‖ :=
    E.T.chart.toContinuousLinearMap.le_opNorm _
  have b : ‖E.T.chart.symm (E.T.chart P.up)‖ ≤ B * ‖E.T.chart P.up‖ :=
    E.T.chart.symm.toContinuousLinearMap.le_opNorm _
  rw [ContinuousLinearEquiv.symm_apply_apply] at b
  mist only [a,b,l,r,s,P.norm_up,one,norm_nonneg P,norm_nonneg (E.T.chart P.up)]

lemma arch_chord {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) :
    E.archD (P+Q) * E.archD (P-Q) =
      E.archD P ^ 2 * E.archD Q ^ 2 * ‖E.T.x Q - E.T.x P‖ := by
  have a := congrArg (fun x ↦ ‖x‖) (E.T.add_sigma' (u := P.up) (v := Q.up)
    (by simpa) (by simpa))
  simp only [norm_mul,norm_pow,E.archMetric,map_add,map_sub,pr_up] at a
  mist only [a,E.archQuad P Q]

lemma arch_x : ∃ C : ℝ, 1 ≤ C ∧ ∀ P, P ≠ 0 →
    E.archD P ^ 2 * max 1 ‖E.T.x P‖ ∈ Set.Icc (1/C) C := by
  obtain ⟨Q,nq,x⟩ := E.T.x_surj 0
  let f P := max (E.archD P ^ 2) (E.archD (P+Q) * E.archD (P-Q) / E.archD Q ^ 2)
  have c : Continuous f := (E.archContinuous.pow _).max
    (((E.archContinuous.comp' (by fun_prop)).mul
      (E.archContinuous.comp' (by fun_prop))).div_const _)

  have pos {P} (ne : P ≠ 0) : 0 < E.archD P :=
    lt_of_le_of_ne (E.archD_nonneg P) (Ne.symm ((E.archD_eq_zero _).not.mpr ne))
  obtain ⟨C,one,h⟩ := bound_pos isCompact_univ c (by
    intro P _
    rcases ne_or_eq P 0 with ne|rfl
    · mist only [pos ne]
    · unfold f; rw [zero_add,zero_sub]
      mist only [pos nq,pos (neg_ne_zero.mpr nq)])
  refine ⟨C,one,fun P np ↦ ?_⟩
  have chord := E.arch_chord np nq
  rw [x,zero_sub,norm_neg] at chord
  rw [show _ * max _ _ = f P by mist only [chord,pos nq]]
  exact h P (Set.mem_univ _)

lemma arch_transport (g : ℂ ≃+* ℂ) : ∃ q : Pt → ℝ, Quadratic q ∧ ∀ z,
    (World.inf g).v (E.T.sigma z) = E.archD (E.auto g (pr z)) * Real.exp (q (pr z)) := by
  let d P := E.archD (E.auto g P)
  have nz P : d P = 0 ↔ P = 0 := by simp [d,archD_eq_zero]
  let v := (World.inf g).v
  let q (P : Pt) := Real.log (v (E.T.sigma P.up) / d P)
  have q0 : q 0 = 0 := by simp [q]
  have eq (z) : v (E.T.sigma z) = d (pr z) * Real.exp (q (pr z)) := by
    unfold q v; rw [E.v_sigma_congr _ (pr_up _)]
    mist +canonProp only [nz (pr z), E.archD_nonneg (E.auto g (pr z)), E.T.sigma_eq_zero z]

  have matchQ (x : E.Match g) :
      Real.exp (q (E.point x)) = ‖E.ratio x‖ * Real.exp (E.archQ (E.auto g (E.point x))) := by
    by_cases h : E.point x = 0
    · rw [h,q0,map_zero,E.archQuad.zero]
      have a := congrArg (fun z ↦ ‖z‖) (E.ratio_sq h)
      simp only [norm_pow,norm_one] at a
      mist only [a,norm_nonneg (E.ratio x)]
    · have a := eq (E.first x)
      unfold v at a
      rw [World.v_inf,E.sigma_ratio,norm_mul,E.archMetric,E.pr_second,E.pr_first] at a
      mist -zeta only [show d (E.point x) ≠ 0 from (nz _).not.mpr h,
        show d (E.point x) = E.archD (E.auto g (E.point x)) from rfl,a]
  have quad (x y : E.Match g) :
      q (E.point x + E.point y) + q (E.point x - E.point y) =
        2*(q (E.point x) + q (E.point y)) := by
    have a := congrArg (fun z ↦ ‖z‖) (E.ratio_parallelogram x y)
    simp only [norm_mul,norm_pow] at a
    have plus := matchQ (x+y)
    rw [map_add,map_add] at plus
    have minus := matchQ (x-y)
    rw [map_sub,map_sub] at minus
    mist -zeta only [plus,minus,matchQ x,matchQ y,a,
      E.archQuad (E.auto g (E.point x)) (E.auto g (E.point y))]

  refine ⟨q,fun P Q ↦ ?_,eq⟩
  simpa only [←pr_first,first_transport,pr_up] using
    quad (E.transport g P.up) (E.transport g Q.up)

lemma arch_metric : ∃ C : ℝ, ∀ g, ∃ q d, E.MetricAt (.inf g) C q d := by
  obtain ⟨A,a,c⟩ := E.arch_compare
  obtain ⟨B,b,x⟩ := E.arch_x
  refine ⟨max A B, fun g ↦ ?_⟩
  obtain ⟨q,quad,m⟩ := E.arch_transport g
  refine ⟨q,fun P ↦ E.archD (E.auto g P), a.trans (le_max_left ..),quad,m,?_,?_,?_,
    fun _ h ↦ h.elim⟩
  · exact fun P ↦ (c _).2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (E.archD_nonneg _))
  · exact fun P ↦ (c _).1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  · intro P np
    obtain ⟨l,r⟩ := x (E.auto g P) (by simpa)
    rw [World.v_inf,←E.auto_x,Set.mem_Icc]
    mist only [l,r,b]

end OAI.NumberTheory.RankCircuits.EC.Model
