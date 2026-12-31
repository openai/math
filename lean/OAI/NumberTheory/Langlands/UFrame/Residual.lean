module

public import OAI.NumberTheory.Langlands.UFrame.SpotRates

/-!
# No residual profit outside an orthogonal assay tube

Suppose phasewise increments f along chart directions have rates R
saturating the modulus of continuity at each phase. Along a zoomed
displacement orthogonal to all those directions, one then cannot see
a positive mean increment at first order.

The key transfer uses concavity for each *fixed* zoom scale, giving
a linear upper bound for rates along chart directions. This bound
passes also to zoomed spots (on both indices at once). Compare against
a large **negative** multiple of the spot's R to conclude.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.UFrame

open MeasureTheory Filter
open scoped Topology RealInnerProductSpace

variable {I : Type} {U : UFrame I} {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ∀ i, Ω i → ℝ} {R : ∀ i, Ω i → E}

private lemma Rates.tail_upper (hf : U.Rates μ f R) (hz : ∀ i y, f 0 i y = 0)
    (x : E) {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    ∀ᶠ z in U.tail μ,
      f (t • x) z.1 z.2 / t ≤ ⟪R z.1 z.2, x⟫ + ε := by
  rw [tail_iff_spot]
  intro w
  have hzero : w.eval (f 0) = 0 := by
    apply w.eval_eq
    simp [hz]
  have hs := (hf.concave w x).slope_le_of_hasDerivAt
      (Set.mem_univ _) (Set.mem_univ _) ht (hf.deriv w x)

  simp only [slope_def_field, zero_smul, hzero, sub_zero] at hs
  have h₁ := ((hf.tame (t • x)).tendsto w).div_const t
  have h₂ := ((hf.rates.tendsto w).inner (tendsto_const_nhds (x := x))).add_const ε
  exact (h₁.eventually_lt h₂ (hs.trans_lt (lt_add_of_pos_right _ hε))).mono
    fun _ h => h.le

variable {T : UFrame ℝ}

private lemma zoom_tail {P : (z : ℝ × I) → Ω z.2 → Prop}
    (h : ∀ᶠ t in T.f, ∀ᶠ z in U.tail μ, P (t,z.1) z.2) :
    ∀ᶠ z in (T.prod U).tail (fun z => μ z.2), P z.1 z.2 := by
  rw [eventually_tail]
  intro s hs
  rw [← eventually_mem_set, eventually_map, eventually_prod]
  filter_upwards [h] with t ht using (eventually_tail.mp ht).eventually hs

omit [InnerProductSpace ℝ E] in
private lemma zoom_tame (T : UFrame ℝ) (h : U.Tame μ R) :
    (T.prod U).Tame (fun z => μ z.2) (fun z => R z.2) where
  compact := by
    obtain ⟨K,hK,h⟩ := h.compact
    exact ⟨K,hK,(eventually_prod T).mpr (Eventually.of_forall fun _ => h)⟩
  meas := (eventually_prod T).mpr (Eventually.of_forall fun _ => h.meas)

private lemma orthogonal {d r : ℝ} {w : E}
    (h : ∀ x, d ≤ ⟪w,x⟫ + ‖w‖ * Real.sqrt (r^2 + ‖x‖^2)) :
    d ≤ 0 := by
  by_contra! hd
  let t := r^2 / (2*d)
  have ht : 0 ≤ t := by unfold t; positivity
  have he : 2*d*t = r^2 := mul_div_cancel₀ _ (by positivity)
  have h' := h (-(t • w))
  rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    Real.norm_of_nonneg ht, neg_add_eq_sub, le_sub_iff_add_le] at h'
  have := pow_le_pow_left₀ (by positivity) h' 2
  rw [mul_pow ‖w‖, Real.sq_sqrt (by positivity)] at this
  rw [← he] at this
  linarith only [this, pow_pos hd 2]


/-- For a displacement with orthogonal limiting distance profile, the response
`D` (increment from chart origin, divided by zoom factor `t`) has nonpositive
limiting mean. -/
theorem Rates.orthogonal_residual (hf : U.Rates μ f R) (hz : ∀ i y, f 0 i y = 0)
    (hp : ∀ᶠ t in T.f, 0 < t)
    (hm : (T.prod U).Thick (fun z => μ z.2))
    (D : (z : ℝ × I) → Ω z.2 → ℝ)
    (hD : ∀ᶠ z in (T.prod U).f, AEStronglyMeasurable (D z) (μ z.2))
    {r : ℝ} {d : E → ℝ × I → ℝ}
    (hd : ∀ x, Tendsto (d x) (T.prod U).f (𝓝 (Real.sqrt (r^2 + ‖x‖^2))))
    (hlip : ∀ x, ∀ᶠ z in (T.prod U).f, ∀ᵐ y ∂μ z.2,
      |D z y - f (z.1 • x) z.2 y / z.1| ≤ ‖R z.2 y‖ * d x z) :
    ∃ a ≤ 0, Tendsto (fun z => ∫ y, D z y ∂μ z.2) (T.prod U).f (𝓝 a) := by
  have hR := zoom_tame T hf.rates
  have hD' : (T.prod U).Tame (fun z => μ z.2) D := by
    refine ⟨?_, hD⟩
    obtain ⟨K,hK,h⟩ := hR.compact
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn continuousOn_id
    let L := Real.sqrt (r^2 + ‖(0:E)‖^2) + 1

    refine ⟨Set.Icc (-(M*L)) (M*L), isCompact_Icc, ?_⟩
    filter_upwards [hlip 0, (hd 0).eventually (ge_mem_nhds (lt_add_one _)), h]
      with z ha hb hc
    filter_upwards [ha,hc] with y he hy
    rw [smul_zero, hz, zero_div, sub_zero] at he
    exact abs_le.mp (he.trans (mul_le_mul_of_nonneg (hM _ hy) hb (norm_nonneg _) (by positivity)))
  refine ⟨_, ?_, hD'.tendsto_mean hm⟩
  have hzmean : (T.prod U).mean (fun z => μ z.2) (fun _ _ => (0 : ℝ)) = 0 := mean_eq (by simp)
  rw [← hzmean]
  refine hD'.mean_mono (Tame.const _) hm fun w => ?_
  rw [w.eval_eq (g := fun _ _ => (0 : ℝ)) tendsto_const_nhds]
  let u := w.eval (fun z => R z.2)
  apply orthogonal (r := r) (w := u)
  intro x
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [add_right_comm _ _ ε]
  refine le_of_tendsto_of_tendsto (hD'.tendsto w)
    ((((hR.tendsto w).inner (tendsto_const_nhds (x := x))).add_const ε).add
       ((hR.tendsto w).norm.mul ((hd x).comp w.fst))) ?_
  apply w.le_tail
  change ∀ᶠ z in (T.prod U).tail (fun z => μ z.2), _
  have hl : ∀ᶠ z in (T.prod U).tail (fun z => μ z.2),
      |D z.1 z.2 - f (z.1.1 • x) z.1.2 z.2 / z.1.1| ≤ ‖R z.1.2 z.2‖ * d x z.1 :=
    eventually_tail_of_ae (hlip x)
  have he := zoom_tail (T := T) (U := U) (μ := μ)
    (P := fun z y => f (z.1 • x) z.2 y / z.1 ≤ ⟪R z.2 y, x⟫ + ε)
    (hp.mono fun _ ht => hf.tail_upper hz x hε ht)
  filter_upwards [hl,he] with z hz he
  exact (sub_le_iff_le_add'.mp (abs_le.mp hz).2).trans (add_le_add_left he _)

end OAI.NumberTheory.Langlands.UFrame
