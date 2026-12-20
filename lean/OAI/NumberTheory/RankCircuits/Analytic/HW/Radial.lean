module

public import OAI.NumberTheory.RankCircuits.Arithmetic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.HW

open Filter
open scoped Topology

variable {E : WeierstrassCurve ℚ} {L L' Λ : ℂ → ℂ}

structure Continued (E : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop where
  euler : Euler E L
  diff : ∀ {s : ℂ}, 1 < s.re → DifferentiableAt ℂ L s

def Estimate (L : ℂ → ℂ) (r : ℕ) : Prop :=
  ∀ c : ℝ, c < r → ∀ᶠ x : ℝ in 𝓝[>] 0, c < x * (logDeriv L (1 + x)).re


theorem IsLFunction.continued (h : IsLFunction E L) : Continued E L :=
  ⟨h.2, fun _ => h.1 _⟩

private theorem logDeriv_congr {z : ℂ} (h : L =ᶠ[𝓝 z] L') : logDeriv L z = logDeriv L' z := by
  simp [logDeriv, h.deriv_eq, h.self_of_nhds]

theorem halfOpen (c : ℝ) : IsOpen {s : ℂ | c < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem halfConvex (c : ℝ) : Convex ℝ {s : ℂ | c < s.re} :=
  convex_halfSpace_gt Complex.reCLM.isLinear c

theorem Continued.analytic (h : Continued E L) : AnalyticOnNhd ℂ L {s | 1 < s.re} :=
  DifferentiableOn.analyticOnNhd (fun _ hs => (h.diff hs).differentiableWithinAt) (halfOpen _)

theorem Euler.eq_near (h : Euler E L) (h' : Euler E L') : L =ᶠ[𝓝 2] L' := by
  filter_upwards [(halfOpen (3 / 2)).mem_nhds (by norm_num)] with z hz using
    (h z hz).unique (h' z hz)

theorem Continued.eq (h : Continued E L) (h' : Continued E L') {s : ℂ} (hs : 1 < s.re) :
    L s = L' s :=
  h.analytic.eqOn_of_preconnected_of_eventuallyEq h'.analytic (halfConvex _).isPreconnected
    (by norm_num) (h.euler.eq_near h'.euler) hs

theorem IsLFunction.unique (h : IsLFunction E L) (h' : IsLFunction E L') : L = L' :=
  AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => h.1.analyticAt z) (fun z _ => h'.1.analyticAt z)
    (h.2.eq_near h'.2)

theorem Estimate.transfer {r} (h : Estimate L r) (h₁ : Continued E L) (h₂ : Continued E L') :
    Estimate L' r := by
  intro c hc
  filter_upwards [h c hc, self_mem_nhdsWithin] with x hx hpos
  have hr : 1 < (1 + (x : ℂ)).re := by simpa using (show 0 < x from hpos)
  rwa [logDeriv_congr (show L' =ᶠ[𝓝 (1+(x:ℂ))] L from
    ((halfOpen 1).eventually_mem hr).mono fun y hy => h₂.eq h₁ hy)]

theorem estimate_iff {r a : ℕ} (h : IsLFunction E L) (ha : analyticOrderAt L 1 = a) :
    Estimate L r ↔ r ≤ a := by
  obtain ⟨g, hg, hne, he⟩ := (h.1.analyticAt 1).analyticOrderAt_eq_natCast.mp ha
  have ht : Tendsto (fun x : ℝ => 1 + (x : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      ((show ContinuousAt (fun x : ℝ => 1 + (x : ℂ)) 0 by fun_prop).tendsto)
  have ht' : Tendsto (fun x : ℝ => (a : ℂ) + x * logDeriv g (1 + x)) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
    simpa [logDeriv] using tendsto_const_nhds (x := (a:ℂ)) |>.add
      ((tendsto_nhdsWithin_of_tendsto_nhds (Complex.continuous_ofReal.tendsto 0)).mul
       ((hg.deriv.div hg hne).continuousAt.tendsto.comp ht))


  have hmain : Tendsto (fun x : ℝ => (x : ℂ) * logDeriv L (1 + x)) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
    refine ht'.congr' ?_
    filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_eventually_nhds.mpr he),
      ht.eventually hg.eventually_analyticAt, ht.eventually (hg.continuousAt.eventually_ne hne)]
      with x hx e d n
    have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast (show 0 < x from hx).ne'
    have hpow : ((1+(x:ℂ))-1) ^ a ≠ 0 := by simpa using pow_ne_zero a hx0
    simp only [smul_eq_mul] at e
    rw [logDeriv_congr e, logDeriv_fun_mul (f := fun z : ℂ => (z-1)^a) _ hpow n (by fun_prop) d.differentiableAt,
      logDeriv_fun_pow (by fun_prop)]
    simp [logDeriv]
    field_simp
  have hr : Tendsto (fun x : ℝ => x * (logDeriv L (1+x)).re) (𝓝[>] 0) (𝓝 (a : ℝ)) := by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp hmain
  constructor
  · intro hL
    have : (r : ℝ) ≤ a := le_of_forall_lt_imp_le_of_dense
      (fun c hc => ge_of_tendsto hr (hL c hc |>.mono fun _ hx => hx.le))
    exact_mod_cast this
  · intro hra c hc
    exact hr.eventually (lt_mem_nhds (hc.trans_le (by exact_mod_cast hra)))


theorem radial_iff_separate : Radial E ↔
    ∀ r : ℕ, (r : Cardinal) ≤ pointRank E →
      ∃ L, Continued E L ∧ (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧ Estimate L r := by
  constructor
  · rintro ⟨L,hL,h,he⟩ r hr
    refine ⟨L, ⟨hL, fun hs => (h _ hs).1⟩, fun s hs => (h s hs).2, ?_⟩
    simpa [Estimate, logDeriv] using he r hr
  · intro h
    obtain ⟨L,hL,hn,-⟩ := h 0 (by simp)
    refine ⟨L, hL.euler, fun s hs => ⟨hL.diff hs, hn s hs⟩, fun r hr => ?_⟩
    obtain ⟨L', hL', -, he⟩ := h r hr
    simpa [Estimate, logDeriv] using he.transfer hL' hL

theorem Radial.nonzero (h : Radial E) (hL : Continued E L) {s : ℂ} (hs : 1 < s.re) :
    L s ≠ 0 := by
  obtain ⟨L',hL',hn,-⟩ := radial_iff_separate.mp h 0 (by simp)
  rw [hL.eq hL' hs]
  exact hn s hs


theorem Radial.rankBound (h : Radial E) : RankBound E := by
  intro L hL
  have htop : analyticOrderAt L 1 ≠ ⊤ := by
    intro ht
    have e : L = fun _ => 0 := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hL.1.analyticAt z)
      (fun _ _ => analyticAt_const) (analyticOrderAt_eq_top.mp ht)
    exact h.nonzero hL.continued (s := 2) (by norm_num) (by rw [e])
  obtain ⟨a,ha⟩ := ENat.ne_top_iff_exists.mp htop
  refine ⟨a, ha.symm, ?_⟩
  by_contra! hlt
  obtain ⟨L',hL',-,he⟩ := radial_iff_separate.mp h (a+1) (by
    simpa [Cardinal.succ_natCast] using Order.succ_le_of_lt hlt)
  exact (Nat.not_succ_le_self _) ((estimate_iff hL ha.symm).mp (he.transfer hL' hL.continued))

theorem IsCompletion.zero_iff (h : IsCompletion E L Λ) {s : ℂ} (hs : 0 < s.re) :
    Λ s = 0 ↔ L s = 0 := by
  obtain ⟨N,hN,e⟩ := h.2.2.1
  rw [e s hs, mul_eq_zero, or_iff_right]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hN.ne' : (N:ℂ) ≠ 0),
    Complex.cpow_def_of_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))]
  exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    (Complex.Gamma_ne_zero_of_re_pos hs)


theorem Radial.ellipticRH (h : Radial E) : EllipticRH E := by
  intro L Λ hcomp s hs
  have hnot {z : ℂ} (hz : 1 < z.re) : Λ z ≠ 0 := fun he =>
    h.nonzero hcomp.1.continued hz ((hcomp.zero_iff (by linarith)).mp he)
  rcases lt_trichotomy s.re 1 with hlt|he|hgt
  · obtain ⟨w,-,e⟩ := hcomp.2.2.2
    exact False.elim (hnot (z := 2-s) (by simp; linarith) (by rw [e, hs, mul_zero]))
  · exact he
  · exact (hnot hgt hs).elim

/-- For any actual completion the radial formulation is equivalent to
the two conclusions for L and Λ. -/
theorem IsCompletion.radial_iff (h : IsCompletion E L Λ) :
    Radial E ↔
      (∃ a : ℕ, analyticOrderAt L 1 = a ∧ pointRank E ≤ a) ∧
      ∀ s : ℂ, Λ s = 0 → s.re = 1 := by
  refine ⟨fun hr => ⟨hr.rankBound L h.1, hr.ellipticRH L Λ h⟩, ?_⟩
  rintro ⟨⟨a, ha, hle⟩, hz⟩
  rw [radial_iff_separate]
  intro r hr
  refine ⟨L, h.1.continued, fun s hs he =>
    hs.ne' (hz s ((h.zero_iff (by linarith)).mpr he)), (estimate_iff h.1 ha).mpr ?_⟩
  exact_mod_cast hr.trans hle

end OAI.NumberTheory.RankCircuits.HW
