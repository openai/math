module

public import OAI.NumberTheory.RankCircuits.Analytic.HW.Radial
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Euler
public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open Filter Set Window DirSeries
open scoped Topology

private lemma same_integral {f F G : ℂ → ℂ} {U : Set ℂ}
    (ho : IsOpen U) (hc : IsPreconnected U)
    (hF : ∀ z ∈ U, HasDerivAt F (f z) z)
    (hG : ∀ z ∈ U, HasDerivAt G (f z) z)
    (h₁ : (1:ℂ) ∈ U) (he : F 1 = G 1) {z} (hz : z ∈ U) : F z = G z := by
  have hd (w) (hw : w ∈ U) : HasDerivAt (fun z => F z - G z) 0 w := by
    rw [← sub_self (f w)]
    exact (hF w hw).sub (hG w hw)
  have h := ho.is_const_of_deriv_eq_zero hc
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz h₁
  exact sub_eq_zero.mp (h.trans (sub_eq_zero.mpr he))


private theorem primitive {f : ℂ → ℂ} (hf : ∀ s, 0 < s.re → DifferentiableAt ℂ f s) (c : ℂ) :
    ∃ F : ℂ → ℂ, F 1 = c ∧ ∀ s, 0 < s.re → HasDerivAt F (f s) s := by
  have hex (z : ℂ) (hz : 0 < z.re) :
      ∃ F : ℂ → ℂ, ∃ U : Set ℂ,
        IsOpen U ∧ Convex ℝ U ∧ 1 ∈ U ∧ z ∈ U ∧ F 1 = c ∧ ∀ s ∈ U, HasDerivAt F (f s) s := by
    obtain ⟨R,hR⟩ := exists_gt (max 1 ((z.re*z.re + z.im*z.im)/(2*z.re)))
    rw [max_lt_iff, div_lt_iff₀ (by cash)] at hR
    let U := Metric.ball (R : ℂ) R
    have hdiff : DifferentiableOn ℂ f U := by
      intro s hs
      have h := lt_of_le_of_lt (Complex.abs_re_le_norm (s-R))
        (by simpa [U, dist_eq_norm] using hs : ‖s-(R : ℂ)‖ < R)
      rw [Complex.sub_re, Complex.ofReal_re] at h
      exact (hf s (by cash)).differentiableWithinAt
    obtain ⟨F,e,d⟩ := hdiff.isExactOn_ball.with_val_at 1 c
    refine ⟨F,U,Metric.isOpen_ball,convex_ball _ _,?_,?_,e,d⟩ <;>
      rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by cash), Complex.sq_norm,
        Complex.normSq_apply] <;> simp <;> cash

  choose! F U ho hc h₁ hz he hd using hex
  refine ⟨fun z => F z z, he 1 (by simp), fun z h => (hd z h z (hz z h)).congr_of_eventuallyEq ?_⟩
  filter_upwards [(ho z h).eventually_mem (hz z h), (halfOpen 0).eventually_mem h] with w hw h'
  exact same_integral ((ho w h').inter (ho z h)) ((hc w h').inter (hc z h)).isPreconnected
    (fun _ hs => hd w h' _ hs.1) (fun _ hs => hd z h _ hs.2) ⟨h₁ w h', h₁ z h⟩
    ((he w h').trans (he z h).symm) ⟨hz w h', hw⟩

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {r : ℕ} {E : WeierstrassCurve ℚ}

def pitch (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (s : ℂ) : ℂ :=
  xlap (K S θ) s / moment s + ((angles S θ).hi S).tone s

lemma pitch_eq {s : ℂ} (hs : 1/2 < s.re) :
    pitch S θ s = (angles S θ).tone s := by
  have h := (angles S θ).ker_lap S (fun i => 2 * Real.cos (ppAngle θ i))
    (fun i hi => Set.indicator_of_mem hi (fun p => 2*Real.cos (ppow i * θ p))) hs
  rw [pitch, K, h, mul_div_cancel_right₀ _ (moment_regular (by cash)).1,
    Table.tone_split _ _ hs]


lemma continued_pitch (hS : Sᶜ.Finite) (hky : RadialScores S θ r)
    (hn : ∀ p ∈ S, Nice E p (θ p)) :
    ∃ L : ℂ → ℂ, Continued E L ∧ (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧
      ∀ s : ℂ, 0 < s.re →
        logDeriv L (1+s) = logDeriv (badPart E hS) (1+s) - pitch S θ s := by
  let T := angles S θ
  let D := fun s => total T.coeff (s+1/2)
  obtain ⟨F, heq, hd⟩ := primitive (f := fun s => -pitch S θ s)
    (fun s hs => ((((xlap_diff (continuous_K _ _) hky.poly_K hs).div
      (moment_regular hs).2 (moment_regular hs).1).add (T.hi_tone_diff S hS hs.le)).neg)) (D 1)
  have he (z : ℂ) (hz : 1/2 < z.re) : F z = D z := by
    refine same_integral (halfOpen (1/2)) (half_conn _)
      (fun s (hs : 1/2 < s.re) => hd s (by cash)) ?_ (by norm_num) heq hz
    intro s (hs : 1/2 < s.re)
    obtain ⟨u,hu,h⟩ := exists_between (show 1 < (s+1/2).re by simp; cash)
    rw [pitch_eq hs]
    exact (((T.coeff_abs hu).hasDerivAt h).comp s ((hasDerivAt_id' s).add_const _)).congr_deriv
      (mul_one _)

  let G (z) := Complex.exp (F (z-1))
  have hg (z : ℂ) (hz : 1 < z.re) : HasDerivAt G (G z * -pitch S θ (z-1)) z := by
    have hf := hd (z-1) (by simpa using hz)
    exact ((hf.comp z ((hasDerivAt_id' z).sub_const _)).congr_deriv (mul_one _)).cexp
  refine ⟨fun z => badPart E hS z * G z, ⟨?_, fun {z} hz =>
    (badPart_reg hS hz.le).1.differentiableAt.mul (hg z hz).differentiableAt⟩,
    fun z hz => mul_ne_zero (badPart_reg hS hz.le).2 (Complex.exp_ne_zero _), ?_⟩
  · intro z hz
    have hs : 1/2 < (z-1).re := by simp; cash
    unfold G
    dsimp only
    rw [he (z-1) hs]
    simpa only [show 1+(z-1)=z by ring] using angles_prod hS hn hs
  · intro z hz
    have hz' : 1 < (1+z).re := by simpa
    have hb := badPart_reg (E := E) hS hz'.le
    have hne : G (1+z) ≠ 0 := Complex.exp_ne_zero _
    erw [logDeriv_mul _ hb.2 hne hb.1.differentiableAt (hg _ hz').differentiableAt, sub_eq_add_neg]
    congr 1
    rw [logDeriv_apply, (hg _ hz').deriv, mul_div_cancel_left₀ _ hne, add_sub_cancel_left]


theorem continued_scores (hS : Sᶜ.Finite) (hky : RadialScores S θ r)
    (hn : ∀ p ∈ S, Nice E p (θ p)) :
    ∃ L : ℂ → ℂ, Continued E L ∧ (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧ Estimate L r := by
  obtain ⟨L,hl,hn,he⟩ := continued_pitch hS hky hn
  refine ⟨L,hl,hn,?_⟩
  let Z (x : ℂ) := logDeriv (badPart E hS) (1+x) - ((angles S θ).hi S).tone x
  have hz : ContinuousAt Z 0 := by
    obtain ⟨hb,hb'⟩ := badPart_reg (E := E) hS (show 1 ≤ ((1:ℂ)+0).re by simp)
    have hu : AnalyticAt ℂ (logDeriv (badPart E hS)) (1+0) := by
      simp only [logDeriv]
      exact hb.deriv.div hb hb'
    exact (hu.continuousAt.comp (continuousAt_const.add continuousAt_id)).sub
      ((angles S θ).hi_tone_diff S hS (by simp)).continuousAt
  intro c hc
  obtain ⟨d,hcd,hdr⟩ := exists_between hc
  have hc' : ContinuousAt (fun x : ℝ => (c-x*(Z x).re)*momentR x) 0 := by
    refine (continuousAt_const.sub (continuousAt_id.mul ?_)).mul momentR_cont.continuousAt
    exact Complex.continuous_re.continuousAt.comp
      ((show ContinuousAt Z ((0:ℝ):ℂ) by simpa).comp Complex.continuous_ofReal.continuousAt)

  have hw : 0 < width^2 := pow_pos width_pos _
  have hlim : ∀ᶠ x : ℝ in 𝓝[>] 0, (c-x*(Z x).re)*momentR x < d*width^2 :=
    hc'.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by
      simpa [momentR_zero] using mul_lt_mul_of_pos_right hcd hw))
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < momentR x :=
    (momentR_cont.tendsto 0 |>.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (momentR_zero.symm ▸ hw))
  filter_upwards [hlim, hpos, hky.lap_K d hdr, self_mem_nhdsWithin] with x hx hp hk hx0
  have e : logDeriv L (1+x) = Z x - ((lap (K S θ) x / momentR x : ℝ) : ℂ) := by
    rw [he x hx0, pitch, xlap_real, moment_real, Complex.ofReal_div]
    unfold Z
    ring
  rw [e, Complex.sub_re, Complex.ofReal_re, mul_sub, ← mul_div_assoc,
    lt_sub_comm, div_lt_iff₀ hp]
  cash only [hk,hx]

end OAI.NumberTheory.RankCircuits.HW
