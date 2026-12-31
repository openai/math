module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Compact localization lemmas for slope detection
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section Call

variable [IsFiniteMeasure μ]

/-- Equality case for calls. -/
lemma ae_eq_of_calls {X Y : Ω → ℝ}
    (iX : Integrable X μ) (iY : Integrable Y μ) (mY : Measurable Y)
    (he : ∀ s, MeasurableSet s →
      (∫ ω in Y ⁻¹' s, X ω ∂μ) = ∫ ω in Y ⁻¹' s, Y ω ∂μ)
    (hb : ∀ t, (∫ ω, max (X ω - t) 0 ∂μ) ≤ ∫ ω, max (Y ω - t) 0 ∂μ) :
    X =ᵐ[μ] Y := by
  classical
  have h (t : ℝ) : ∀ᵐ ω ∂μ, max (X ω - t) 0 = if t ≤ Y ω then X ω - t else 0 := by
    let s := Y ⁻¹' Ici t
    have ms : MeasurableSet s := mY measurableSet_Ici
    let a ω := max (X ω - t) 0
    let b := s.indicator (fun ω => X ω - t)
    have ia : Integrable a μ := (iX.sub (integrable_const t)).sup (integrable_const _)
    have ib : Integrable b μ := (iX.sub (integrable_const t)).indicator ms
    have nn : 0 ≤ᵐ[μ] a - b := .of_forall fun ω => sub_nonneg.mpr (by
      unfold b
      rw [indicator_apply]
      split <;> simp [a])
    have hz : a - b =ᵐ[μ] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae nn (ia.sub ib)).mp
        (le_antisymm ?_ (integral_nonneg_of_ae nn))
      rw [integral_sub' ia ib, sub_nonpos]
      apply (hb t).trans
      unfold b
      rw [integral_indicator ms, integral_sub iX.integrableOn
        (integrable_const t).integrableOn, he _ measurableSet_Ici,
        ← integral_sub iY.integrableOn (integrable_const t).integrableOn, ← integral_indicator ms]
      refine le_of_eq (integral_congr_ae (.of_forall fun ω => ?_))
      rw [indicator_apply]
      change _ = if t ≤ Y ω then _ else _
      split
      · exact max_eq_left (by linarith)
      · exact max_eq_right (by linarith)
    filter_upwards [hz] with ω hω
    exact (show a ω = b ω from sub_eq_zero.mp hω).trans (indicator_apply _ _ _)
  filter_upwards [ae_all_iff.mpr (fun t : ℚ => h t)] with ω hw
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
    specialize hw q
    rw [ite_eq_left h2.le] at hw
    linarith [le_max_right (X ω - q) 0]
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
    specialize hw q
    rw [ite_eq_right h1.not_ge] at hw
    linarith [le_max_left (X ω - q) 0]

end Call

variable {Y : Type*} [TopologicalSpace Y]

/-- Localization of positive normalized value for an additive price. -/
lemma zoom_positive [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [IsFiniteMeasure μ] {p : Ω → Y} (hp : Measurable p)
    {K : Set Y} (hK : IsCompact K) (hr : ∀ᵐ ω ∂μ, p ω ∈ K)
    {α : Set Ω → ℝ}
    (hadd : ∀ {s t}, MeasurableSet s → MeasurableSet t → Disjoint s t →
      α (s ∪ t) = α s + α t)
    (hz : ∀ {s}, MeasurableSet s → μ.real s = 0 → α s = 0)
    {s} (hs : MeasurableSet s) (hpos : 0 < α s) :
    ∃ y ∈ K, ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ 𝓝 y,
      ∃ t ⊆ s ∩ p ⁻¹' u, MeasurableSet t ∧ 0 < μ.real t ∧ δ < α t / μ.real t := by
  have hμ : 0 < μ.real s :=
    lt_of_le_of_ne measureReal_nonneg (fun h => hpos.ne' (hz hs h.symm))
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (div_pos hpos hμ)
  by_contra! hf
  let Good (k : Set Y) := ∃ u, k ⊆ u ∧ IsOpen u ∧
    ∀ t ⊆ s ∩ p ⁻¹' u, MeasurableSet t → α t ≤ δ * μ.real t
  have combine {t v} (ht : MeasurableSet t) (hv : MeasurableSet v)
      (hi : α (t ∩ v) ≤ δ * μ.real (t ∩ v))
      (hd : α (t \ v) ≤ δ * μ.real (t \ v)) : α t ≤ δ * μ.real t := by
    have d : Disjoint (t ∩ v) (t \ v) := by clear * - t v; grind
    rw [show t = t ∩ v ∪ (t \ v) by clear * - t v; grind,
      hadd (ht.inter hv) (ht.diff hv) d, measureReal_union d (ht.diff hv), mul_add]
    exact add_le_add hi hd
  have : Good K := by
    refine hK.induction_on ?_ ?_ ?_ ?_
    · refine ⟨_, subset_rfl, isOpen_empty, fun t ht mt => ?_⟩
      have e : μ.real t = 0 := by simp [show t = ∅ by simpa using ht]
      simp [hz mt e, e]
    · rintro _ _ h ⟨_, hv, rest⟩
      exact ⟨_, h.trans hv, rest⟩
    · rintro _ _ ⟨u, hu, ou, gu⟩ ⟨v, hv, ov, gv⟩
      have m := hp ou.measurableSet
      refine ⟨_, union_subset_union hu hv, ou.union ov, fun t ht mt => combine mt m
        (gu _ (fun ω hx => ⟨(ht hx.1).1, hx.2⟩) (mt.inter m))
        (gv _ (fun ω hx => ⟨(ht hx.1).1,
          Or.resolve_left (ht hx.1).2 hx.2⟩) (mt.diff m))⟩
    · intro x hx
      obtain ⟨u, ux, hu⟩ := hf x hx δ hδ
      obtain ⟨v, hv, ov, vx⟩ := mem_nhds_iff.mp ux
      refine ⟨v, mem_nhdsWithin_of_mem_nhds (ov.mem_nhds vx), _, subset_rfl, ov,
        fun t ht mt => ?_⟩
      rcases eq_or_lt_of_le (show 0 ≤ μ.real t from measureReal_nonneg) with e | h
      · simp [hz mt e.symm, ← e]
      · exact (div_le_iff₀ h).mp (hu t (fun ω hx => ⟨(ht hx).1, hv (ht hx).2⟩) mt h)
  obtain ⟨u, hu, ou, gu⟩ := this
  have m := hp ou.measurableSet
  apply not_le.mpr ((lt_div_iff₀ hμ).mp hδ')
  refine combine hs m (gu _ subset_rfl (hs.inter m)) ?_
  have h : μ.real (s \ (p ⁻¹' u)) = 0 := by
    have : ∀ᵐ ω ∂μ, ω ∉ s \ (p ⁻¹' u) := hr.mono (fun _ hw h => h.2 (hu hw))
    simp [ae_iff] at this
    simp [Measure.real, show μ (s \ p ⁻¹' u) = 0 from this]
  simp [hz (hs.diff m) h, h]

lemma tendsto_zoom [IsFiniteMeasure μ] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {f : Y → H} {p : Ω → Y} {y : Y}
    (i : Integrable (fun ω => f (p ω)) μ) (hc : ContinuousAt f y)
    (s : {u : Set Y // u ∈ 𝓝 y} → Set Ω)
    (hs : ∀ u, s u ⊆ p ⁻¹' u.val) (hp : ∀ u, 0 < μ.real (s u)) :
    Tendsto (fun u => (μ.real (s u))⁻¹ • ∫ ω in s u, f (p ω) ∂μ)
      atBot (𝓝 (f y)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let v : {u : Set Y // u ∈ 𝓝 y} :=
    ⟨_, hc.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hε))⟩
  filter_upwards [eventually_le_atBot v] with u hu
  rw [dist_eq_norm, ← mul_lt_mul_iff_left₀ (hp u)]
  rw [mul_comm _ (μ.real _), ← Real.norm_of_nonneg (hp u).le, ← norm_smul, smul_sub,
    Real.norm_of_nonneg (hp u).le, smul_inv_smul₀ (hp u).ne', ← setIntegral_const,
    ← integral_sub i.integrableOn (integrable_const _).integrableOn]
  refine lt_of_le_of_lt
    (norm_setIntegral_le_of_norm_le_const (C := ε / 2) (measure_lt_top _ _) ?_)
    (mul_lt_mul_of_pos_right (half_lt_self hε) (hp u))
  intro ω hw
  rw [← dist_eq_norm]
  exact le_of_lt (hu (hs u hw))

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
