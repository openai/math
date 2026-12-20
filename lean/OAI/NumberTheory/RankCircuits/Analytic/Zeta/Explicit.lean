module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Arch
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Decay
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Partial

/-! Explicit formula in the two-integral normalization. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open Set Complex Moments Filter DirSeries

variable {K : Type*} [Field K] [NumberField K]

def Spectrum.signal (w : Spectrum K) (x : ℝ) :=
  ((((x:ℂ)^w.z + (x:ℂ)^(1-w.z)) - 1) - x) / (2*w.z*(1-w.z))

def waves (K : Type*) [Field K] [NumberField K] (x : ℝ) :=
  ∑' w : Spectrum K, w.signal x

lemma cpow_le {z : ℂ} (hz : 0 < z.re) {x : ℝ} (hx : x ∈ Moments.I) :
    ‖(x:ℂ)^z‖ ≤ 1 := by
  rcases hx.1.eq_or_lt with e | hp
  · have hn : z ≠ 0 := by intro he; simp [he] at hz
    rw [← e, ofReal_zero, zero_cpow hn, norm_zero]
    exact zero_le_one
  rw [norm_cpow_eq_rpow_re_of_pos hp]
  exact Real.rpow_le_one hx.1 hx.2 hz.le

variable [IsGalois ℚ K]

namespace Spectrum

variable (w : Spectrum K)

lemma strip' : 0 < (1-w.z).re := by rw [sub_re, one_re]; exact sub_pos.mpr w.strip.2

lemma norm_signal {x : ℝ} (hx : x ∈ Moments.I) : ‖w.signal x‖ ≤ 2*w.mass := by
  rw [signal, mass, norm_div, norm_mul, norm_mul, norm_ofNat, mul_assoc, div_mul_eq_div_div_swap,
    ← mul_div_assoc]
  have hp := norm_pos_iff.mpr w.ne
  have hq := norm_pos_iff.mpr w.one_sub_ne
  have hj := norm_sub_le (((x:ℂ)^w.z + (x:ℂ)^(1-w.z))-1) (x:ℂ)
  rw [norm_real, Real.norm_of_nonneg hx.1] at hj
  have hk := norm_sub_le ((x:ℂ)^w.z + (x:ℂ)^(1-w.z)) 1
  rw [norm_one] at hk
  cash [cpow_le w.strip.1 hx, cpow_le w.strip' hx, hx.2,
    norm_add_le ((x:ℂ)^w.z) ((x:ℂ)^(1-w.z))]

lemma signal_moment (n : ℕ) :
    Moment n w.signal (-w.fraction (n+2)) := by
  have u := (unit n).cast
  have v := (linear n).cast
  push_cast at u v
  refine (((((Moments.cpow n w.strip.1).add (Moments.cpow n w.strip')).sub u).sub v).div _).reval ?_
  rw [fraction, show (n:ℂ)+w.z+1 = -(1-(n+2)-w.z) by ring,
    show (n:ℂ)+(1-w.z)+1 = n+2-w.z by ring]
  have ha : 1 - ((n:ℂ)+2) - w.z ≠ 0 := by
    intro e; apply_fun Complex.re at e; simp at e; cash [w.strip.1]
  have hb : (n:ℂ)+2-w.z ≠ 0 := by
    intro e; apply_fun Complex.re at e; simp at e; cash [w.strip.2]
  field_simp [w.ne, w.one_sub_ne]
  ring

end Spectrum

variable (K)

lemma waves_sum {x : ℝ} (hx : x ∈ Moments.I) :
    HasSum (fun w : Spectrum K ↦ w.signal x) (waves K x) :=
  ((summable_mass K).mul_left 2 |>.of_norm_bounded (fun w ↦ w.norm_signal hx)).hasSum

lemma wave_moment (n : ℕ) : Moment n (waves K) (-formGrad K (n+2)) := by
  have := countable_spectrum K
  have hm := Moment.tsum_both (fun w : Spectrum K ↦ w.signal_moment n)
    ((summable_mass K).mul_left 2) (by
      intro w x hx
      rw [RCLike.ofReal_eq_complex_ofReal, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hx.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans
        (w.norm_signal hx))
  refine hm.1.reval (tendsto_nhds_unique (hm.2.hasSum.comp (packet_top K)) ?_)
  simp only [Function.comp_def, Finset.sum_neg_distrib]
  exact (partial_limit K (by simp; cash)).neg

def ramps (x : ℝ) := ∑' q : PP, von K q * max (Real.exp (-q.y)-x) 0

omit [NumberField K] [IsGalois ℚ K] in
lemma ramps_cut (x t : ℝ) (hx : Real.exp (-t) ≤ x) :
    ramps K x = ∑ q ∈ through t, von K q * max (Real.exp (-q.y)-x) 0 := by
  refine tsum_eq_sum (fun q hq ↦ ?_)
  rw [mem_through, not_le] at hq
  rw [max_eq_right (sub_nonpos.mpr ((Real.exp_le_exp.mpr (neg_le_neg hq.le)).trans hx)),
    mul_zero]

private lemma bound {x c : ℝ} (hx : x ∈ Moments.I) (hc : 0 ≤ c)
    (n : ℕ) (hn : 0 < n) (m : ℝ) (hm : 0 ≤ m) :
    ‖x^n * (m * max (c-x) 0)‖ ≤ m * c^2 := by
  by_cases h : x ≤ c
  · have hp : x^n ≤ x := by
      cases n with
      | zero => cases hn
      | succ n => rw [pow_succ]; exact mul_le_of_le_one_left hx.1 (pow_le_one₀ hx.1 hx.2)
    rw [max_eq_left (sub_nonneg.mpr h), mul_left_comm,
      Real.norm_of_nonneg (mul_nonneg hm (mul_nonneg (pow_nonneg hx.1 _) (sub_nonneg.mpr h)))]
    apply mul_le_mul_of_nonneg_left _ hm
    cash [hx.1]
  rw [max_eq_right (by cash)]
  cash

lemma ramps_moment (n : ℕ) (hn : 0 < n) :
    Moment n (fun x ↦ (ramps K x : ℂ)) (pitch K (n+2)) := by
  have hc (q : PP) : Real.exp (-q.y) ∈ Moments.I :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr q.y_pos.le)⟩
  have hm := Moment.tsum_both
    (fun q ↦ (ramp n (hc q)).smul (von K q)) (abs_von K (σ := 2) (by norm_num))
    (fun q x hx ↦ by
      rw [norm_real, Real.norm_of_nonneg (von_nonneg K q),
        show -2*q.y = (2:ℕ)* -q.y by cash, Real.exp_nat_mul]
      exact bound hx (hc q).1 n hn _ (von_nonneg K q))
  refine hm.1.cast.reval ?_
  rw [pitch, total, Complex.ofReal_tsum]
  refine tsum_congr fun q ↦ ?_
  rw [term, ← Real.exp_nat_mul]
  push_cast
  ring_nf

def offsetTerm := d K / 2 * Real.eulerMascheroniConstant - C K

lemma explicit {x : ℝ} (hx : x ∈ Ioc 0 1) :
    waves K x = (( (1-x)*Real.log x + offsetTerm K * (1-x) +
      d K / 2 * arch (k K) x + ramps K x : ℝ) : ℂ) := by
  refine moment_unique (g := fun x ↦ (( (1-x)*Real.log x + offsetTerm K * (1-x) +
    d K / 2 * arch (k K) x + ramps K x : ℝ) : ℂ)) ?_ hx
  intro j
  let n := 2*j+2
  have hn : 0 < n := by omega
  refine ⟨_, wave_moment K n, ?_⟩
  obtain ⟨m,hm⟩ : k K ∣ n+2 := by rcases k_cases K with h|h <;> rw [h] <;> omega
  have h := ((((poleTerm n hn).add ((line n).smul (offsetTerm K))).cast.add
    ((arch_moment (k K) n m (by rcases k_cases K with h|h <;> omega) hm).smul
      ((d K : ℂ)/2))).add (ramps_moment K n hn))
  change Moment n _ _
  push_cast at h ⊢
  refine h.reval ?_
  rw [offsetTerm, formGrad]
  push_cast
  ring

end OAI.NumberTheory.RankCircuits.Zeta
