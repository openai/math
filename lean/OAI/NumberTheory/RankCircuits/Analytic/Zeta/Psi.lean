module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Modulus

/-! PNT difference quotients. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open Filter Set DirSeries Real
open scoped Topology

variable (K : Type*) [Field K]

def psi (t : ℝ) := ∑ q ∈ through t, von K q

def err (t : ℝ) := ramps K (exp (-t)) - t

lemma psi_nonneg (t) : 0 ≤ psi K t :=
  Finset.sum_nonneg fun _ _ ↦ von_nonneg ..

lemma psi_mono : Monotone (psi K) := by
  intro t u h
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ von_nonneg ..)
  exact fun _ hq ↦ mem_through.mpr ((mem_through.mp hq).trans h)

lemma support (t u : ℝ) :
    exp (-t)*psi K t * (1 - exp (-u)) ≤ u + (err K (t+u) - err K t) := by
  let S := through (max t (t+u))
  have hs : through t ⊆ S := fun _ hq ↦ mem_through.mpr ((mem_through.mp hq).trans
    (le_max_left ..))
  have h :
      psi K t * (exp (-t) - exp (-(t+u))) + ramps K (exp (-t)) ≤
        ramps K (exp (-(t+u))) := by
    rw [psi, Finset.sum_mul, ramps_cut K _ t le_rfl,
      ramps_cut K _ (max t (t+u)) (by gcongr; exact le_max_right ..),
      ← Finset.sum_add_distrib]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun q _ _ ↦
      mul_nonneg (von_nonneg K q) (le_max_right ..)))
    refine Finset.sum_le_sum fun q hq ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (von_nonneg K q)
    cash [exp_le_exp.mpr (neg_le_neg (mem_through.mp hq))]
  have he : exp (-(t+u)) = exp (-t) * exp (-u) := by rw [neg_add_rev, exp_add, mul_comm]
  cash unfold [err]

lemma quotient {t h δ : ℝ} (hp : 0 < h) (hs : h ≤ 1/2)
    (hu : |err K (t+h) - err K t| ≤ δ)
    (hl : |err K (t+ -h) - err K t| ≤ δ) :
    |exp (-t)*psi K t - 1| * h ≤ 2*(h^2+δ) := by
  have u := support K t h
  have l := support K t (-h)
  rw [neg_neg] at l
  have hu' := Real.norm_exp_sub_one_sub_id_le (by cash : ‖-h‖ ≤ 1)
  have hl' := Real.norm_exp_sub_one_sub_id_le (by cash : ‖h‖ ≤ 1)
  simp only [norm_neg, Real.norm_eq_abs, sq_abs] at hu' hl'
  generalize exp (-t) * psi K t = y at *
  rcases le_total 1 y with hy | hy
  · rw [abs_of_nonneg (by cash only [hy])]
    have hx : (y-1) * (1-exp (-h)) ≤ h^2+δ := by cash only [u,hu,hu']
    have he : h ≤ 2*(1-exp (-h)) := by cash only [hu',hp,hs]
    cash only [hx,he,hy,y-1]
  · rw [abs_of_nonpos (by cash only [hy])]
    have hx : (1-y) * (exp h-1) ≤ h^2+δ := by cash only [l,hl,hl']
    have he : h ≤ 2*(exp h-1) := by cash only [hl',hp,hs]
    cash only [hx,he,hy,1-y]

variable [NumberField K] [IsGalois ℚ K]

lemma err_wave :
    ∃ C M : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
    |err K t - ((waves K (exp (-t))).re + M)| ≤ C * exp (-t) * (1+t) := by
  have hd : 0 < d K/2 := by cash [d_pos K]
  obtain ⟨A,hA,h⟩ := arch_small (k := k K) (by cash [k_cases K])
  refine ⟨1 + |offsetTerm K| + d K/2 * A,
    -(offsetTerm K + d K/2 * arch (k K) 0), by positivity, fun t ht ↦ ?_⟩
  have hx : exp (-t) ∈ Ioc 0 1 := ⟨exp_pos _, exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  rw [explicit K hx, Complex.ofReal_re, log_exp]
  have he := h _ (Ioc_subset_Icc_self hx)
  rw [log_exp, abs_neg, abs_of_nonneg ht] at he
  have hm := (abs_le.mp he)
  rw [abs_le]
  constructor <;> cash only [ht,hx.1,hd,hm,d K / 2, |offsetTerm K| * exp (-t)] unfold [err]

lemma err_limit : ∃ L, Tendsto (err K) atTop (𝓝 L) := by
  obtain ⟨C,M,_,h⟩ := err_wave K
  have hv := Real.tendsto_exp_neg_atTop_nhds_zero
  have ht : Tendsto (fun t ↦ exp (-t)) atTop (𝓝[Moments.I] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv, by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩⟩
  have hw := (waves_cont (K := K) 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp ht
  refine ⟨_, ((Complex.continuous_re.tendsto _).comp hw |>.add_const M).congr_dist ?_⟩
  have ha := (hv.add (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).const_mul C
  simp only [add_zero, mul_zero, pow_one] at ha
  refine squeeze_zero' (Eventually.of_forall (fun _ ↦ dist_nonneg)) ?_ ha
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [dist_comm, Real.dist_eq]
  exact (h t ht).trans (by cash)

lemma psi_limit : Tendsto (fun t ↦ exp (-t)*psi K t) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let h := min (ε/5) (1/2)
  have hp : 0 < h := by cash unfold [h]
  obtain ⟨L,hL⟩ := err_limit K
  have hs (u : ℝ) : ∀ᶠ t in atTop, |err K (t+u)-err K t| ≤ h^2 := by
    have ht := (hL.comp (tendsto_atTop_add_const_right _ u tendsto_id)).sub hL
    rw [sub_self] at ht
    filter_upwards [Metric.tendsto_nhds.mp ht (h^2) (by positivity)] with t ht
    exact le_of_lt (by simpa [Real.dist_eq] using ht)
  filter_upwards [hs h, hs (-h)] with t hr hl
  rw [Real.dist_eq]
  apply lt_of_mul_lt_mul_right _ hp.le
  exact (quotient K hp (min_le_right ..) hr hl).trans_lt (by cash unfold [h])

lemma err_diff (rh : RH K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t u : ℝ), 1 ≤ t → |u| ≤ exp (-t/2) →
      |err K (t+u) - err K t| ≤ C * exp (-t) * (1+t)^2 := by
  obtain ⟨A,M,hA,h⟩ := err_wave K
  obtain ⟨B,hB,hw⟩ := waves_sub rh
  refine ⟨4*A+B, by positivity, fun t u ht hu ↦ ?_⟩
  have hu' : |u| ≤ 1 := hu.trans (exp_le_one_iff.mpr (by cash))
  have he : exp (-(t+u)) ≤ 3*exp (-t) := by
    rw [neg_add_rev, exp_add]
    gcongr
    cash [exp_le_exp.mpr (show -u ≤ 1 by cash), exp_one_lt_d9]
  have h₁ := (h t (by cash)).trans (show _ ≤ A * exp (-t) * (1+t)^2 by
    gcongr; cash)
  have ht0 : 0 ≤ t+u := by cash
  have h₂ := (h (t+u) ht0).trans (show _ ≤ A*(3*exp (-t))*(1+t)^2 by
    gcongr; cash)
  have h₃ := (Complex.abs_re_le_norm _).trans (hw t (-u) ht (by cash))
  rw [show -t + -u = -(t+u) by cash, Complex.sub_re] at h₃
  cash only [h₁,h₂,h₃]

lemma psi_effective (rh : RH K) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      |psi K t - exp t| ≤ C * exp (t/2) * (1+t)^2 := by
  obtain ⟨D,hD,h⟩ := err_diff K rh
  have hp := psi_nonneg K 1
  let C := 4*(D+1) + psi K 1 + exp 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun t ht ↦ ?_⟩
  rcases le_total t 1 with hl | hl
  · calc
      _ ≤ C := by cash [psi_nonneg K t, psi_mono K hl, exp_pos t, exp_le_exp.mpr hl] unfold [C]
      _ ≤ _ :=
          le_trans (le_mul_of_one_le_right hC.le (one_le_exp_iff.mpr (by cash)))
            (le_mul_of_one_le_right (by positivity) (by cash))
  let u := exp (-t/2)/2
  have hx := exp_pos (-t/2)
  have hy : 0 < u := by positivity
  have hu : |u| ≤ exp (-t/2) := by cash unfold [u]
  have hu' : u ≤ 1/2 := by cash [exp_le_one_iff.mpr (show -t/2 ≤ 0 by cash)] unfold [u]
  have hq := quotient K hy hu' (h t u hl hu) (h t (-u) hl (by rwa [abs_neg]))
  have hu2 : u^2 = exp (-t)/4 := by
    rw [div_pow, pow_two (exp _), ← exp_add, add_halves]
    norm_num
  have he : exp (-t) * psi K t - 1 = exp (-t) * (psi K t - exp t) := by
    rw [mul_sub, ← exp_add]; simp
  rw [hu2, he, abs_mul, abs_of_pos (exp_pos _)] at hq
  have hq' : |psi K t - exp t| * u ≤ 2*(1/4+D*(1+t)^2) := by
    apply le_of_mul_le_mul_left _ (exp_pos (-t))
    cash only [hq]
  apply le_of_mul_le_mul_right _ hy
  refine hq'.trans ?_
  have hcc : 4*(D+1) ≤ C := by cash [exp_pos 1] unfold [C]
  rw [mul_right_comm _ ((1+t)^2), mul_assoc C _ u,
    show exp (t/2)*u = 1/2 by unfold u; rw [← mul_div_assoc, ← exp_add, neg_div, add_neg_cancel,
      exp_zero]]
  cash only [ht,hcc,(1+t)^2]

end OAI.NumberTheory.RankCircuits.Zeta
