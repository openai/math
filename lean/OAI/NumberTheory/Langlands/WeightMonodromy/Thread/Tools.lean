module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Model
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Trial

/-! # Energy and congruence tests -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Filter Topology MeasureTheory

variable {K : Type} [Field K] {T : Thermal K} {A : Row Wires} {x y : T.Raw A} {J q : ℝ}

namespace Thermal

lemma integral_tendsto {f : ∀ i, T.Sample i → ℝ} (hf : ∀ i, Measurable (f i))
    (h : Tendsto (fun z => f z.1 z.2) T.trial (𝓝 q)) :
    Tendsto (fun i => ∫ w, f i w ∂(T.μ i)) omega.f (𝓝 q) := by
  have hi : ∀ᶠ i in omega.f, Integrable (f i) (T.μ i) := by
    filter_upwards [T.eventually_trial.mp
      (h.norm.eventually (ge_mem_nhds (lt_add_one _)))] with i hi
    exact .of_bound (hf i).aestronglyMeasurable _ (ae_of_all _ hi)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨r,h₁,h₂⟩ := exists_between ha
    filter_upwards [hi, T.eventually_trial.mp (h.eventually (le_mem_nhds h₂))] with i hi hr
    apply h₁.trans_le
    simpa using integral_mono (integrable_const r) hi hr
  · obtain ⟨r,h₁,h₂⟩ := exists_between hb
    filter_upwards [hi, T.eventually_trial.mp (h.eventually (ge_mem_nhds h₁))] with i hi hr
    apply lt_of_le_of_lt _ h₂
    simpa using integral_mono hi (integrable_const r) hr

lemma Prices.Q_eq [ThreadAPI] (h : T.Prices x y J q) :
    T.Q x y J = Real.exp (q / J) := by
  refine (integral_tendsto (f := fun i w => Real.exp ((T.price x y J i w).toReal / J))
    (fun i => ?_) ?_).limUnder_eq
  · exact ((T.rawLaw.measurable_price x y J i).ereal_toReal.div_const J).exp
  · apply Tendsto.rexp
    apply Tendsto.div_const
    simpa [Function.comp_def] using (EReal.tendsto_toReal (EReal.coe_ne_top q) (EReal.coe_ne_bot q)).comp h

end Thermal

lemma tendsto_exp_negSq (c : ℝ) :
    Tendsto (fun J : ℝ => J ^ 2 * (Real.exp (c / J ^ 2) - 1))
      atTop (𝓝 c) := by
  have hl : Tendsto (fun J : ℝ => c / J ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have hu : Tendsto (fun J : ℝ => c * Real.exp (c / J ^ 2)) atTop (𝓝 c) := by
    simpa using hl.rexp.const_mul c
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with J hJ
    rw [← div_le_iff₀' (sq_pos_of_pos hJ), le_sub_iff_add_le]
    exact Real.add_one_le_exp _
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with J hJ
    rw [← le_div_iff₀' (sq_pos_of_pos hJ), mul_div_right_comm]
    set d := c / J ^ 2
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-d)) (Real.exp_pos d).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith

lemma expansion_first {F : ℝ → ℝ} {m d : ℝ}
    (h : Tendsto (fun J => J ^ 2 * (F J - 1 - m / J)) atTop (𝓝 d)) :
    Tendsto (fun J => J * (F J - 1)) atTop (𝓝 m) := by
  rw [← zero_add m]
  refine ((h.div_atTop tendsto_id).add_const m).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with J hJ
  dsimp
  field_simp
  ring

namespace Model

variable (M : Model T) (hx : x.Good) (hy : y.Good)
include hx hy

/-- Identification by an independent expansion. -/
lemma identify {m d : ℝ}
    (h : Tendsto (fun J => J ^ 2 * (T.Q x y J - 1 - m / J)) atTop (𝓝 (d / 2))) :
    rk (M.pt x) - rk (M.pt y) = m ∧ dist (M.pt x) (M.pt y) ^ 2 = d := by
  obtain rfl := tendsto_nhds_unique (expansion_first (M.expansion hx hy)) (expansion_first h)
  exact ⟨rfl, by linarith [tendsto_nhds_unique (M.expansion hx hy) h]⟩

lemma energy [ThreadAPI] {d : ℝ}
    (h : ∀ J : ℝ, 0 < J → T.Prices x y J (d / (2 * J))) :
    rk (M.pt x) = rk (M.pt y) ∧ dist (M.pt x) (M.pt y) ^ 2 = d := by
  rw [← sub_eq_zero]
  apply M.identify hx hy
  refine (tendsto_exp_negSq (d/2)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with J hJ
  rw [(h J hJ).Q_eq, zero_div, sub_zero]
  ring_nf

lemma eq_of_prices [ThreadAPI]
    (h : ∀ J : ℝ, 0 < J → T.Prices x y J 0) :
    M.pt x = M.pt y := by
  simpa using (M.energy hx hy (d := 0) (by simpa)).2

lemma pt_congr_dn [ThreadAPI]
    (h : ∀ᶠ i in omega.f, ∀ t, x.dn i t = y.dn i t) :
    M.pt x = M.pt y := by
  refine M.eq_of_prices hx hy fun _ hJ => (hy.prices_self hJ).congr' ?_
  filter_upwards [T.tendsto_trial.eventually h] with z hz
  unfold Thermal.price
  rw [hz]

end Model

namespace Thermal.Raw

lemma Good.congr (hx : x.Good)
    (h : ∀ᶠ i in omega.f, ∀ t, x.dn i t = y.dn i t ∧ x.up i t = y.up i t) :
    y.Good where
  supported := by
    filter_upwards [hx.supported,h] with i hi hi' t
    rw [← (hi' t).1, ← (hi' t).2]
    exact hi _
  partner J hJ ε hε := by
    filter_upwards [hx.partner J hJ ε hε,h] with i hi hi' w
    unfold price
    rw [← (hi' _).1, ← (hi' _).2]
    exact hi _
  bounded_dn J hJ := by
    obtain ⟨C,hC⟩ := hx.bounded_dn J hJ
    refine ⟨C, ?_⟩
    filter_upwards [hC,h] with i hi hi' w
    unfold price
    rw [← (hi' _).1]
    exact hi _
  bounded_up J hJ := by
    obtain ⟨C,hC⟩ := hx.bounded_up J hJ
    refine ⟨C, ?_⟩
    filter_upwards [hC,h] with i hi hi' w
    unfold price
    rw [← (hi' _).2]
    exact hi _

end Thermal.Raw

lemma Model.pt_congr [ThreadAPI] (M : Model T) (hx : x.Good)
    (h : ∀ᶠ i in omega.f, ∀ t, x.dn i t = y.dn i t ∧ x.up i t = y.up i t) :
    M.pt x = M.pt y :=
  M.pt_congr_dn hx (hx.congr h) (h.mono fun _ hi t => (hi t).1)

variable [ThreadAPI] {B : Row Wires}

lemma Thermal.Prices.mul {z u : T.Raw B} {r : ℝ} (h : T.Prices x y J q)
    (k : T.Prices z u J r) :
    T.Prices (x.mul z) (y.mul u) J (q+r) := by
  unfold Prices
  simp_rw [T.rawLaw.price_mul, EReal.coe_add]
  exact (EReal.continuousAt_add_coe_coe q r).tendsto.comp (h.prodMk_nhds k)

lemma Model.energy_centered (M : Model T) (hx : x.Good) {d : ℝ}
    (h : ∀ J : ℝ, 0 < J → T.Prices x 0 J (d / (2 * J))) :
    M.sys.Centered (M.pt x) := by
  have h0 := Thermal.Raw.good_zero (T := T) (A := A)
  have one := (M.energy hx h0 h).2
  have two := (M.energy (hx.mul hx) (h0.mul h0) (d := d+d) (fun J hJ => by
    rw [add_div]; exact (h J hJ).mul (h J hJ))).2
  rw [M.pt_zero] at one
  rw [M.pt_mul hx hx, M.pt_mul h0 h0, M.pt_zero, M.sys.mul_zero_zero] at two
  rw [LMS.Centered,two,one,two_mul]

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
