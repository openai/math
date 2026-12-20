module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Euler
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Xi
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-! Completion and analytic identity/log derivative. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open Complex Filter Set
open scoped Topology

variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

lemma moments : FinMoments K := by
  intro s hs; rw [moment_form K hs]; exact ENNReal.ofReal_lt_top

lemma moment_pos {s : ℝ} (hs : 1 < s) : 0 < moment K s := by
  rw [moment_form K hs]
  exact ENNReal.ofReal_pos.mpr
    (mul_pos (infFactor_pos K (by cash)) (Real.exp_pos _))

lemma moment_real {s : ℝ} (hs : 1 < s) :
    (moment K s).toReal = infFactor K s * Real.exp (logits K s).re := by
  rw [moment_form K hs, ENNReal.toReal_ofReal]
  exact mul_nonneg (infFactor_pos K (by cash)).le (Real.exp_pos _).le

lemma pole_positive : 0 < pole K :=
  pole_pos K (moments K 2 (by norm_num)) (moment_pos K (by norm_num))

lemma xi_entire : Differentiable ℂ (xi K) := entire_xi K (moments K)

structure Jet (f : ℂ → ℂ) (v s : ℂ) : Prop where
  nz : f s ≠ 0
  hd : HasDerivAt f (f s * v) s

namespace Jet
variable {f g : ℂ → ℂ} {s a b : ℂ}

lemma mul (hf : Jet f a s) (hg : Jet g b s) : Jet (fun z ↦ f z * g z) (a+b) s :=
  ⟨mul_ne_zero hf.nz hg.nz, (hf.hd.mul hg.hd).congr_deriv (by ring)⟩

lemma const (c : ℂ) (hc : c ≠ 0) : Jet (fun _ ↦ c) 0 s :=
  ⟨hc, (hasDerivAt_const s c).congr_deriv (by simp)⟩

lemma pow (hf : Jet f a s) (n : ℕ) : Jet (fun z ↦ f z ^ n) (n * a) s := by
  induction n with
  | zero => simpa using const (s := s) _ one_ne_zero
  | succ n ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hf

lemma of_exp (hf : HasDerivAt f a s) : Jet (fun z ↦ exp (f z)) a s :=
  ⟨exp_ne_zero _, hf.cexp⟩

lemma of_deriv (hf : HasDerivAt f a s) (hne : f s ≠ 0) : Jet f (a / f s) s :=
  ⟨hne, hf.congr_deriv (by field_simp)⟩

lemma congr (hf : Jet f a s) (e : g =ᶠ[𝓝 s] f) : Jet g a s :=
  ⟨e.self_of_nhds.trans_ne hf.nz, by rw [e.self_of_nhds]; exact hf.hd.congr_of_eventuallyEq e⟩

lemma logDeriv_eq (hf : Jet f a s) : logDeriv f s = a := by
  rw [logDeriv_apply, hf.hd.deriv, div_eq_iff hf.nz, mul_comm]

end Jet

def regular (s : ℂ) :=
  s * (exp (C K * s) * (Gamma (s / k K) / 2)^copies K)

variable {s : ℂ}

lemma regular_jet (hs : 0 < s.re) :
    Jet (regular K) (1/s + (C K + d K / 2 * digamma (s/k K))) s := by
  have hsn : s ≠ 0 := fun e ↦ (by simp [e] at hs)
  have hsk : 0 < (s/(k K : ℂ)).re := by
    simp
    exact div_pos hs (k_pos K)
  refine (Jet.of_deriv (hasDerivAt_id' s) hsn).mul (Jet.mul ?_ ?_)
  · exact Jet.of_exp (((hasDerivAt_id' s).const_mul _).congr_deriv (mul_one _))
  have hd := differentiableAt_Gamma (s/k K) fun m e ↦ by
    rw [e, neg_re, natCast_re] at hsk
    cash
  have hn := Gamma_ne_zero_of_re_pos hsk
  have h := hd.hasDerivAt.comp s ((hasDerivAt_id' s).div_const (k K : ℂ))
  have hk : (k K : ℂ) ≠ 0 := by exact_mod_cast (k_pos K).ne'
  have hc := congrArg ofReal (copies_eq K)
  push_cast at hc
  convert! (Jet.of_deriv (h.div_const 2) (div_ne_zero hn (by norm_num))).pow (copies K) using 1
  rw [digamma_def, logDeriv_apply, hc]
  simp only [Function.comp_apply]
  field_simp

def form (s : ℂ) :=
  regular K s * (s - 1) * exp (logits K s)

def formGrad (s : ℂ) :=
  1/s + (C K + d K / 2 * digamma (s/k K)) + 1/(s-1) - pitch K s

lemma form_jet (hs : 1 < s.re) :
    Jet (form K) (formGrad K s) s := by
  have hne : s ≠ 1 := fun e ↦ (by simp [e] at hs)
  exact ((regular_jet K (by cash)).mul (Jet.of_deriv
    ((hasDerivAt_id' s).sub_const 1) (sub_ne_zero.mpr hne))).mul (Jet.of_exp (deriv_logits K hs))

lemma axis_freq (P : ℂ → Prop) (x : ℝ) (h : ∀ y : ℝ, x < y → P y) :
    ∃ᶠ s in 𝓝[≠] (x : ℂ), P s := by
  have ht : Tendsto ofReal (𝓝[>] x) (𝓝[≠] (x : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds,
        (eventually_mem_nhdsWithin).mono (fun _ hy ↦ ofReal_injective.ne (ne_of_gt hy))⟩
  intro hn
  obtain ⟨y, hy, hny⟩ := ((eventually_mem_nhdsWithin).and (ht.eventually hn)).exists
  exact hny (h y hy)

lemma formula (hs : 1 < s.re) : xi K s = form K s := by
  have hd : DifferentiableOn ℂ (form K) {z | 1 < z.re} :=
    fun z hz ↦ (form_jet K hz).hd.differentiableAt.differentiableWithinAt
  have h2 : 1 < ((2 : ℝ) : ℂ).re := by norm_num
  refine ((xi_entire K).differentiableOn.analyticOnNhd
    (DirSeries.half_open 1)).eqOn_of_preconnected_of_frequently_eq
      (hd.analyticOnNhd (DirSeries.half_open 1)) (DirSeries.half_conn 1)
      (z₀ := ((2 : ℝ) : ℂ)) h2 (axis_freq _ 2 ?_) hs
  intro y hy
  have hy' : 1 < y := by cash
  rw [xi_real K (moments K) hy', moment_real K hy', infFactor, form, regular]
  push_cast
  rw [(sum_real_logits K hy').2, ← Gamma_ofReal]
  push_cast
  ac_rfl

lemma xi_jet (hs : 1 < s.re) : Jet (xi K) (formGrad K s) s :=
  (form_jet K hs).congr (by
    filter_upwards [(DirSeries.half_open 1).mem_nhds hs] with z hz using formula K hz)

end OAI.NumberTheory.RankCircuits.Zeta
