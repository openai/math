module

public import OAI.NumberTheory.Langlands.Profile.StrictCover
import OAI.NumberTheory.Langlands.Profile.Mass

/-! Exhaust profiles from within by compact "tight" pieces. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open Filter Function _root_.MeasureTheory Topology TopologicalSpace Set TimeGroup
open scoped NNReal ENNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

@[expose] def Tight (A : Profile G) : Prop := IsClosed A.subgraph

lemma Tight.shadow_eq {A : Profile G} (h : Tight A) : A.shadow = A.subgraph :=
  h.closure_eq

variable [T2Space G]

lemma Tight.tsupport {A : Profile G} (h : Tight A) : tsupport A = support A := by
  refine IsClosed.closure_eq ?_
  have : support A = Prod.fst '' A.shadow := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨_, A.shadow_mem ((A.nonneg _).lt_of_ne hx.symm), rfl⟩
    · rw [h.shadow_eq]
      rintro _ ⟨p,hp,rfl⟩
      exact hp.1.ne'
  rw [this]
  exact (A.isRoof_shadow.compact.image continuous_fst).isClosed

lemma Tight.profile [BorelSpace G] {A : Profile G} (h : Tight A) :
    A.isRoof_shadow.profile = A := by
  refine le_antisymm ((A.isRoof_shadow.profile_le A).mpr ?_) (fun x => A.le_roof_shadow x)
  rw [h.shadow_eq]
  exact fun _ hp => hp.2.2

private lemma exhaust {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {s : Set X} (hs : MeasurableSet s) (μ : Measure X) [SFinite μ] :
    ∃ K : ℕ → Set X, Monotone K ∧ (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ s) ∧
      ∀ᵐ x ∂μ, x ∈ s → ∃ n, x ∈ K n := by
  obtain ⟨ν, _, hμ,_⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  obtain ⟨u,_,hu,hl⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one (α := ℝ≥0∞))
  choose K hk hc hm using fun n =>
    hs.exists_isCompact_sdiff_lt (μ := ν) (measure_ne_top _ _) (hu n).1.ne'
  refine ⟨accumulate K, monotone_accumulate,
    fun n => (finite_Iic n).isCompact_biUnion (fun i _ => hc i),
    fun n => iUnion₂_subset fun i _ => hk i, ?_⟩
  rw [ae_iff]
  refine hμ (le_zero_iff.mp ((ge_of_tendsto hl) ?_))
  refine .of_forall fun n => le_trans (measure_mono ?_) (hm n).le
  intro x hx
  simp only [mem_ofPred_eq, Classical.not_imp, not_exists] at hx
  exact ⟨hx.1, fun hxk => hx.2 n (mem_iUnion₂.mpr ⟨n, le_rfl, hxk⟩)⟩

variable [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]

omit [CompactSpace G] in
private lemma tight_restrict (A : Profile G) {c : ℝ≥0} (hc : 0 < c)
    {K : Set (TimeGroup G × ℝ)} (hk : IsCompact K)
    (he : ∀ p ∈ K, 0 < A p.1 ∧ A p.1 = p.2) :
    Tight (c • A.restrict (hk.image continuous_fst).measurableSet) := by
  let Y := c • A.restrict (hk.image continuous_fst).measurableSet
  let f : (TimeGroup G × ℝ) × ℝ → TimeGroup G × ℝ :=
    fun p => (p.1.1, p.2 * (c * p.1.2))
  suffices Y.subgraph = f '' (K ×ˢ Icc 0 1) by
    change IsClosed Y.subgraph
    rw [this]
    exact ((hk.prod isCompact_Icc).image (by unfold f; fun_prop)).isClosed
  have hy x : Y x = c * (Prod.fst '' K).indicator A x := rfl
  have fy p (hp : p ∈ K) : 0 < Y p.1 ∧ Y p.1 = c * p.2 := by
    rw [hy, indicator_of_mem (mem_image_of_mem _ hp)]
    exact ⟨mul_pos hc (he p hp).1, by rw [(he p hp).2]⟩
  apply Subset.antisymm
  · rintro ⟨x,t⟩ ⟨hx,h0,ht⟩
    change 0 < Y x at hx
    have : x ∈ Prod.fst '' K := by
      by_contra hxk
      exact hx.ne' (by rw [hy, indicator_of_notMem hxk, mul_zero])
    obtain ⟨p,hp,rfl⟩ := this
    refine ⟨(p,t/Y p.1), ⟨hp, div_nonneg h0 hx.le, (div_le_one hx).mpr ht⟩, ?_⟩
    simp only [f, ← (fy p hp).2, div_mul_cancel₀ _ hx.ne']
  · rintro _ ⟨⟨p,t⟩, ⟨hp,h0,h1⟩,rfl⟩
    change (p.1, t * (c * p.2)) ∈ Y.subgraph
    obtain ⟨hx,he⟩ := fy p hp
    rw [← he]
    exact ⟨hx, mul_nonneg h0 hx.le, mul_le_of_le_one_left hx.le h1⟩

/-- Approaching from below (also scaling down, for endpoint widths). -/
structure Tightening (A : Profile G) (μ : Measure (TimeGroup G)) (u : ℕ → ℝ≥0)
    (F : ℕ → Profile G) : Prop where
  strict : ∀ n, u n < 1
  mono : Monotone F
  bound : ∀ n, F n ≤ u n • A
  tight : ∀ n, Tight (F n)
  limit : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (A x))

lemma exists_tightening (A : Profile G) (μ : Measure (TimeGroup G)) [SFinite μ] {u : ℕ → ℝ≥0}
    (hu : Monotone u) (hs : ∀ n, u n ∈ Ioo 0 1) (ht : Tendsto u atTop (𝓝 1))
    {s : Set (TimeGroup G)} (hm : MeasurableSet s) (ha : ∀ᵐ x ∂μ, x ∈ s) :
    ∃ F, Tightening A μ u F ∧ ∀ n, Function.support (F n) ⊆ s := by
  let g := fun x => (x, A x)
  have mg : Measurable g := measurable_id.prodMk A.measurable
  have mg' : Measurable (fun p : TimeGroup G × ℝ => A p.1) :=
    A.measurable.comp measurable_fst
  let W := {p : TimeGroup G × ℝ | p.1 ∈ s ∧ 0 < A p.1 ∧ A p.1 = p.2}
  have mw : MeasurableSet W :=
    (measurable_fst hm).inter ((measurableSet_lt measurable_const mg').inter
      (measurableSet_eq_fun mg' measurable_snd))
  obtain ⟨K,hmono,hc,hk,he⟩ := exhaust mw (μ.map g)
  let F n := u n • A.restrict ((hc n).image continuous_fst).measurableSet
  have hF n x : F n x = u n * (Prod.fst '' K n).indicator A x := rfl
  have hb (n) : F n ≤ u n • A := by
    intro x
    rw [hF, smul_apply]
    exact mul_le_mul_of_nonneg_left (indicator_le_self' (fun _ _ => A.nonneg _) x) (u n).coe_nonneg
  refine ⟨F, ⟨fun n => (hs n).2, ?_, hb, fun n =>
    tight_restrict _ (hs n).1 (hc n) (fun _ hp => (hk n hp).2), ?_⟩, ?_⟩
  · intro n m h x
    by_cases hx : x ∈ Prod.fst '' K n
    · rw [hF, hF, indicator_of_mem hx, indicator_of_mem (image_mono (hmono h) hx)]
      exact mul_le_mul_of_nonneg_right (hu h) (A.nonneg x)
    · rw [hF, indicator_of_notMem hx, mul_zero]
      exact (F m).nonneg _
  · filter_upwards [ae_of_ae_map mg.aemeasurable he, ha] with x hx hxs
    have : Tendsto (fun n => (u n : ℝ) * A x) atTop (𝓝 (A x)) := by
      simpa using (NNReal.tendsto_coe.mpr ht).mul_const (A x)
    refine this.congr' ?_
    rcases (A.nonneg x).eq_or_lt with he|hp
    · refine .of_forall fun n => ?_
      by_cases hx : x ∈ Prod.fst '' K n <;> simp [hF,hx,← he]
    · obtain ⟨n,hn⟩ := hx ⟨hxs,hp,rfl⟩
      filter_upwards [eventually_ge_atTop n] with m hm
      simp only [hF, indicator_of_mem (show x ∈ Prod.fst '' K m from ⟨g x,hmono hm hn,rfl⟩)]
  · intro n x hx
    have : x ∈ Prod.fst '' K n := by
      by_contra h
      exact hx (by simp [hF,h])
    obtain ⟨p,hp,rfl⟩ := this
    exact (hk n hp).1

variable {u : ℕ → ℝ≥0} {μ : Measure (TimeGroup G)} {A : Profile G} {F : ℕ → Profile G}

lemma exists_tightening' (A : Profile G) (μ : Measure (TimeGroup G)) [SFinite μ]
    (hu : Monotone u) (hs : ∀ n, u n ∈ Ioo 0 1) (ht : Tendsto u atTop (𝓝 1)) :
    ∃ F, Tightening A μ u F := by
  obtain ⟨F,h,-⟩ := A.exists_tightening μ hu hs ht MeasurableSet.univ (.of_forall mem_univ)
  exact ⟨F,h⟩

section
omit [T2Space G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]

lemma tendsto_fee_mono (h : Monotone F)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (A x))) :
    Tendsto (fun n => (F n).fee μ) atTop (𝓝 (A.fee μ)) := by
  have he : A.fee μ = ⨆ n, (F n).fee μ := by
    unfold fee
    let g := fun n x => ENNReal.ofReal (F n x)
    have hg : Monotone g := fun _ _ hn x => ENNReal.ofReal_le_ofReal (h hn x)
    rw [← lintegral_iSup (fun n => (F n).measurable.ennreal_ofReal) hg]
    apply lintegral_congr_ae
    exact ht.mono fun x hx => tendsto_nhds_unique
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx)
      (tendsto_atTop_iSup (fun _ _ hn => hg hn x))
  rw [he]
  exact tendsto_atTop_iSup fun _ _ hn => fee_mono _ (h hn)

lemma Tightening.tendsto_fee (h : A.Tightening μ u F) :
    Tendsto (fun n => (F n).fee μ) atTop (𝓝 (A.fee μ)) :=
  tendsto_fee_mono h.mono h.limit

lemma Tightening.le (h : A.Tightening μ u F) (n) : F n ≤ A :=
  (h.bound n).trans fun x => mul_le_of_le_one_left (A.nonneg x)
    (show (u n : ℝ) ≤ 1 by exact_mod_cast (h.strict n).le)

end

omit [T2Space G] [SecondCountableTopology G] in
lemma Tightening.tendsto [Group G] [IsTopologicalGroup G] (h : A.Tightening (kappa G) u F) :
    Tendsto F atTop (𝓝 A) := by
  have hm : Tendsto (fun n => (F n).mass) atTop (𝓝 A.mass) := by
    simpa only [Function.comp_def, fee_kappa, ENNReal.toReal_ofReal (mass_nonneg _)]
      using (ENNReal.tendsto_toReal (by simp [fee_kappa])).comp h.tendsto_fee
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_of_le (h.le _)]
  simpa using tendsto_const_nhds (x := A.mass) |>.sub hm

end OAI.NumberTheory.Langlands.Profile
