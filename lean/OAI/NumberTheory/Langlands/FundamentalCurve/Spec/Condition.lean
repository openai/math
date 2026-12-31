module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Paying on events and approximating with a countable family

We use localization on label events both to recover equality at zero-cost
labels and to specialize a mixed identity. These are elementary conditional
expectation arguments, expressed as inequalities of integrals on events.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open Filter MeasureTheory Set
open scoped Topology

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]

/-- Measurable from a label (usually the limited label before splitting). -/
def Visible (μ : Measure Ω) (t : Ω → T) (f : Ω → ℝ) : Prop :=
  ∃ g, Measurable g ∧ f =ᵐ[μ] g ∘ t

variable {μ : Measure Ω} {t : Ω → T} {ι : Type*} [Countable ι] {g : ι → Ω → ℝ}

lemma Visible.comp {f : Ω → ℝ} (h : Visible μ t f)
    {k : ℝ → ℝ} (hk : Measurable k) : Visible μ t (k ∘ f) := by
  obtain ⟨_, h1, h2⟩ := h
  exact ⟨_, hk.comp h1, h2.fun_comp k⟩

variable [Nonempty ι]

lemma integral_nonpos_of_approx (ht : Measurable t) (hv : ∀ i, Visible μ t (g i))
    (ha : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ i, g i x < ε)
    {f : ι → Ω → ℝ} (hi : ∀ i, Integrable (f i) μ)
    (hc : ∀ i s, MeasurableSet s → (∫ x in t ⁻¹' s, f i x ∂μ) ≤ 0)
    {F D : Ω → ℝ} (hF : Integrable F μ) (hD : Integrable D μ)
    (hle : ∀ ε : ℝ, 0 < ε → ∀ i, ∀ᵐ x ∂μ, g i x < ε → F x ≤ f i x + ε * D x) :
    (∫ x, F x ∂μ) ≤ 0 := by
  choose k hk he using hv
  have eq : ∀ᵐ x ∂μ, ∀ i, g i x = k i (t x) := ae_all_iff.mpr he
  obtain ⟨e, sur⟩ := exists_surjective_nat ι
  suffices h : ∀ ε : ℝ, 0 < ε → (∫ x, F x ∂μ) ≤ ε * ∫ x, D x ∂μ by
    have t : Tendsto (fun x => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ge_of_tendsto (t.mul_const (∫ x, D x ∂μ)) (eventually_mem_nhdsWithin.mono h)
  intro ε hε
  let A n := k (e n) ⁻¹' Iio ε
  let B n := t ⁻¹' disjointed A n
  have m n : MeasurableSet (disjointed A n) :=
    MeasurableSet.disjointed (fun i => hk _ measurableSet_Iio) _
  have d : Pairwise (Function.onFun Disjoint B) :=
    fun _ _ h => (disjoint_disjointed A h).preimage t
  have all : ∀ᵐ x ∂μ, x ∈ ⋃ n, B n := by
    filter_upwards [eq, ha] with x eq ha
    obtain ⟨i, hi⟩ := ha ε hε
    obtain ⟨n, rfl⟩ := sur i
    rw [eq] at hi
    unfold B
    rw [← preimage_iUnion, iUnion_disjointed]
    exact mem_iUnion.mpr ⟨n, hi⟩
  rw [← sub_nonpos, ← integral_const_mul, ← integral_sub hF (hD.const_mul ε),
    ← Measure.restrict_eq_self_of_ae_mem all]
  have j : Integrable (fun x => F x - ε * D x) μ := hF.sub (hD.const_mul ε)
  rw [integral_iUnion (fun n => ht (m n)) d j.integrableOn]
  refine tsum_nonpos fun n => le_trans ?_ (hc (e n) _ (m n))
  refine integral_mono_ae j.integrableOn (hi _).integrableOn ?_
  rw [EventuallyLE, ae_restrict_iff' (ht (m n))]
  filter_upwards [eq, hle ε hε (e n)] with x eq hx using
    fun h => sub_le_iff_le_add.mpr (hx (by rw [eq]; exact disjointed_subset A n h))

lemma exists_low_cost [IsFiniteMeasure μ] (ht : Measurable t)
    (hv : ∀ i, Visible μ t (g i)) (ha : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ i, g i x < ε)
    {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) (hg : ∀ i, Integrable (g i) μ)
    (hn : ∀ i, ∀ᵐ x ∂μ, 0 ≤ f i x + g i x)
    (hc : ∀ i s, MeasurableSet s →
      (∫ x in t ⁻¹' s, f i x ∂μ) ≤ ∫ x in t ⁻¹' s, g i x ∂μ) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ i, f i x + g i x < ε := by
  let J i x := f i x + g i x
  let F x := ⨅ i, J i x
  have hJ i : Integrable (J i) μ := (hf i).add (hg i)
  have nn : 0 ≤ᵐ[μ] F := (ae_all_iff.mpr hn).mono fun _ h => le_ciInf h
  have le i : F ≤ᵐ[μ] J i := (ae_all_iff.mpr hn).mono fun _ h =>
    ciInf_le ⟨0, forall_mem_range.mpr h⟩ _
  have hF : Integrable F μ := by
    inhabit ι
    refine (hJ default).mono' (AEMeasurable.iInf fun i => (hJ i).aemeasurable).aestronglyMeasurable ?_
    filter_upwards [nn, le default] with x h h'
    rwa [Real.norm_eq_abs, abs_of_nonneg h]
  have hz : F =ᵐ[μ] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae nn hF).mp
      (le_antisymm ?_ (integral_nonneg_of_ae nn))
    refine integral_nonpos_of_approx ht hv ha (fun i => (hf i).sub (hg i)) ?_
      hF (integrable_const (2 : ℝ)) ?_
    · intro i s hs
      rw [integral_sub' (hf i).integrableOn (hg i).integrableOn]
      exact sub_nonpos.mpr (hc i s hs)
    · intro ε _ i
      refine (le i).mono fun x h hx => h.trans ?_
      change f i x + g i x ≤ f i x - g i x + _
      linarith
  filter_upwards [hz] with x hx
  intro ε hε
  exact exists_lt_of_ciInf_lt (hx.trans_lt hε)

omit [Nonempty ι] in
lemma low_cost_local [IsFiniteMeasure μ] (ht : Measurable t)
    (hv : ∀ i, Visible μ t (g i))
    {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) (hg : ∀ i, Integrable (g i) μ)
    (hn : ∀ i, ∀ᵐ x ∂μ, 0 ≤ f i x + g i x)
    (hc : ∀ i s, MeasurableSet s →
      (∫ x in t ⁻¹' s, f i x ∂μ) ≤ ∫ x in t ⁻¹' s, g i x ∂μ) :
    ∀ᵐ x ∂μ, (∀ ε : ℝ, 0 < ε → ∃ i, g i x < ε) →
      ∀ ε : ℝ, 0 < ε → ∃ i, f i x + g i x < ε := by
  rcases isEmpty_or_nonempty ι with h | h
  · filter_upwards with x hx using (h.false (hx 1 one_pos).choose).elim
  choose k hk he using hv
  obtain ⟨e, _, he0, he'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let A := {y | ∀ n, ∃ i, k i y < e n}
  have hA : MeasurableSet A := by
    unfold A
    simp_rw [ofPred_forall, ofPred_exists]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i => hk i measurableSet_Iio
  have eq : ∀ᵐ x ∂μ, ∀ i, g i x = k i (t x) := ae_all_iff.mpr he
  have z : ∀ᵐ x ∂μ.restrict (t ⁻¹' A), ∀ ε : ℝ, 0 < ε → ∃ i, f i x + g i x < ε := by
    refine exists_low_cost ht (fun i => ⟨_, hk i, ae_restrict_of_ae (he i)⟩) ?_
      (fun i => (hf i).integrableOn) (fun i => (hg i).integrableOn)
      (fun i => ae_restrict_of_ae (hn i)) ?_
    · rw [ae_restrict_iff' (ht hA)]
      filter_upwards [eq] with x hx ha ε hε
      obtain ⟨n, hn⟩ := (he'.eventually (gt_mem_nhds hε)).exists
      obtain ⟨i, hi⟩ := ha n
      exact ⟨i, (hx i).trans_lt (hi.trans hn)⟩
    · intro i s hs
      rw [Measure.restrict_restrict (ht hs), ← preimage_inter]
      exact hc i _ (hs.inter hA)
  rw [ae_restrict_iff' (ht hA)] at z
  filter_upwards [eq, z] with x hx hz ha
  apply hz
  intro n
  obtain ⟨i, hi⟩ := ha _ (he0 n)
  exact ⟨i, (hx i).symm.trans_lt hi⟩

variable {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]

open TopologicalSpace

omit [Nonempty ι] in
/-- Given continuous costs `f` and `g` on a parameter space with conditional
mean of `f` at most the visible `g` and `f+g ≥ 0`, then almost surely
`g = 0` implies `f ≤ 0`, even allowing the parameter to depend on the
sample. Hypotheses need only hold on a countable dense set. -/
lemma nonpos_on_zero_locus [IsFiniteMeasure μ]
    {j : ι → E} (hj : DenseRange j) {f g : E → Ω → ℝ}
    (ht : Measurable t)
    (hf : ∀ x, Continuous (f · x)) (hg : ∀ x, Continuous (g · x))
    (if_ : ∀ i, Integrable (f (j i)) μ)
    (ig : ∀ i, Integrable (g (j i)) μ)
    (hv : ∀ i, Visible μ t (g (j i)))
    (hn : ∀ i, ∀ᵐ x ∂μ, 0 ≤ f (j i) x + g (j i) x)
    (hc : ∀ i s, MeasurableSet s →
      (∫ x in t ⁻¹' s, f (j i) x ∂μ) ≤ ∫ x in t ⁻¹' s, g (j i) x ∂μ) :
    ∀ᵐ x ∂μ, ∀ z, g z x = 0 → f z x ≤ 0 := by
  have k (U : countableBasis E) := low_cost_local ht
    (fun (i : {i // j i ∈ U.val}) => hv i.val) (fun i => if_ i.val)
    (fun i => ig i.val) (fun i => hn i.val) (fun i => hc i.val)
  filter_upwards [ae_all_iff.mpr k] with x hx z hz
  by_contra! hpos
  obtain ⟨ε, hε, hε'⟩ := exists_between hpos
  have hzn : z ∈ {y | ε < f y x + g y x} := by simpa [hz]
  obtain ⟨U, hu, hzu, hs⟩ := (isBasis_countableBasis E).exists_subset_of_mem_open
    hzn (isOpen_lt continuous_const ((hf x).add (hg x)))
  obtain ⟨i, hi⟩ := hx ⟨U, hu⟩ (by
    intro δ hδ
    obtain ⟨i, hi1, hi2⟩ := hj.exists_mem_open
      (((isBasis_countableBasis E).isOpen hu).inter (isOpen_lt (hg x) continuous_const))
      ⟨z, hzu, hz.trans_lt hδ⟩
    exact ⟨⟨i, hi1⟩, hi2⟩) ε hε
  exact hi.asymm (hs i.property)

lemma ae_ae_swap {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [SFinite μ] [SFinite ν] {p : Ω × Ω' → Prop} (h : ∀ᵐ a ∂μ.prod ν, p a) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p (x, y) :=
  have e : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae h)

section Rigidity

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [Nonempty ι] in
/-- Rigidity from a partner spanning set. Compare a mark `A` with a countable family
`B (j i)` from an independent frame. Their predicted squared lengths of sums are
visible before splitting. Assume on visible events the integrated variance
with a univariate defect is bounded by these predictions (`hc`). Then from an
a.e. sample of the partner family, explaining enough of that sample explains the whole
first mark and its defect vanishes. -/
lemma rigidity {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Ω → V} {B : E → Ω' → V} {v : Ω → H} {w : E → Ω' → H}
    {D : Ω → ℝ} {t : Ω × Ω' → T}
    {j : ι → E} (hj : DenseRange j)
    (hB : ∀ b, Continuous (B · b)) (hw : ∀ b, Continuous (w · b))
    (iA : MemLp A 2 μ) (iB : ∀ i, MemLp (B (j i)) 2 ν)
    (iv : MemLp v 2 μ) (iw : ∀ i, MemLp (w (j i)) 2 ν)
    (iD : Integrable D μ) (hD : 0 ≤ᵐ[μ] D)
    (ht : Measurable t)
    (hv : ∀ i, Visible (μ.prod ν) t fun p => ‖A p.1 + B (j i) p.2‖ ^ 2)
    (hc : ∀ i s, MeasurableSet s →
      (∫ p in t ⁻¹' s, D p.1 + ‖v p.1 + w (j i) p.2‖ ^ 2 ∂μ.prod ν)
      ≤ ∫ p in t ⁻¹' s, ‖A p.1 + B (j i) p.2‖ ^ 2 ∂μ.prod ν) :
    ∀ᵐ b ∂ν, ∀ e : V →L[ℝ] H, (∀ y, ∃ z, B z b = y ∧ w z b = e y) →
      ∀ᵐ a ∂μ, v a = e (A a) ∧ D a = 0 := by
  have hvw (i) : Integrable (fun p => ‖v p.1 + w (j i) p.2‖ ^ 2) (μ.prod ν) :=
    MemLp.integrable_norm_pow (by
      norm_num
      exact (iv.comp_measurePreserving measurePreserving_fst).add
        ((iw i).comp_measurePreserving measurePreserving_snd)) (by decide)
  have hAB (i) : Integrable (fun p => ‖A p.1 + B (j i) p.2‖ ^ 2) (μ.prod ν) :=
    MemLp.integrable_norm_pow (by
      norm_num
      exact (iA.comp_measurePreserving measurePreserving_fst).add
        ((iB i).comp_measurePreserving measurePreserving_snd)) (by decide)
  have iD' : Integrable (fun p => D p.1) (μ.prod ν) :=
    (measurePreserving_fst.integrable_comp iD.1).mpr iD

  have h := ae_ae_swap (nonpos_on_zero_locus hj
    (f := fun z p => D p.1 + ‖v p.1 + w z p.2‖ ^ 2)
    (g := fun z p => ‖A p.1 + B z p.2‖ ^ 2) ht
    (fun p => continuous_const.add (((continuous_const.add (hw p.2)).norm).pow _))
    (fun p => ((continuous_const.add (hB p.2)).norm).pow _)
    (fun i => iD'.add (hvw i)) hAB hv
    (fun i => (measurePreserving_fst.quasiMeasurePreserving.ae hD).mono fun _ h =>
      add_nonneg (add_nonneg h (sq_nonneg _)) (sq_nonneg _)) hc)
  filter_upwards [h] with b hb e he
  filter_upwards [hb, hD] with a ha hd
  change 0 ≤ D a at hd
  obtain ⟨z, hz, hw⟩ := he (-A a)
  specialize ha z (by simp [hz])
  change D a + ‖v a + w z b‖ ^ 2 ≤ 0 at ha
  rw [hw, map_neg, ← sub_eq_add_neg] at ha
  constructor
  · rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
    linarith [sq_nonneg ‖v a - e (A a)‖]
  · linarith [sq_nonneg ‖v a - e (A a)‖]

end Rigidity

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma integrable_inner {f g : Ω → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫_ℝ) μ :=
  (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr (by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2])

/-- In an inner product against the defect `v`, replace a partner vector by
a desired prediction `A`, here assuming `-A` is pointwise in the closure of
the range and the distances are visible. We state the sign needed to exploit
the mean - square estimate. -/
lemma mixed_nonneg [IsFiniteMeasure μ] {A v : Ω → H} {B : ι → Ω → H}
    (iA : MemLp A 2 μ) (iB : ∀ i, MemLp (B i) 2 μ) (iv : MemLp v 2 μ)
    (ha : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ i, ‖A x + B i x‖ < ε)
    (ht : Measurable t)
    (hv : ∀ i, Visible μ t fun x => ‖A x + B i x‖)
    (hc : ∀ i s, MeasurableSet s → (∫ x in t ⁻¹' s, ⟪v x, B i x⟫_ℝ ∂μ) ≤ 0) :
    0 ≤ ∫ x, ⟪v x, A x⟫_ℝ ∂μ := by
  rw [← neg_nonpos, ← integral_neg]
  refine integral_nonpos_of_approx ht hv ha (fun i => integrable_inner iv (iB i)) hc
    (integrable_inner iv iA).neg ((iv.integrable (by norm_num)).norm) ?_
  intro ε _ i
  refine .of_forall fun x hx => ?_
  have h := (abs_le.mp (abs_real_inner_le_norm (v x) (A x + B i x))).1
  rw [inner_add_right] at h
  nlinarith [norm_nonneg (v x)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
