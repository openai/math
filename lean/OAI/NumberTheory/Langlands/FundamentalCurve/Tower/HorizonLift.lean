module

public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
import OAI.NumberTheory.Langlands.TimeGroup.Skew
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonLaw
import OAI.NumberTheory.Langlands.Horizon

/-!
# Horizon laws ascend a projective limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower


open ArithmeticIntersections

open Filter _root_.MeasureTheory Set Topology TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K] [SecondCountableTopology K]
  {ν : Nat.Primes → Measure K} [∀ p, IsFiniteMeasure (ν p)]

omit [MeasurableSpace K] [BorelSpace K] [T2Space K] [SecondCountableTopology K] in
private lemma upper (q : LieQuotient K)
    {f : TimeGroup K → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ u : TimeGroup q.G → ℝ, Continuous u ∧ HasCompactSupport u ∧
      (∀ z, f z ≤ u (TimeGroup.map q.proj z)) ∧
      ∀ z : TimeGroup K, ∃ g ∈ q.kernel, u (TimeGroup.map q.proj z) = f (z.1, g * z.2) := by
  let Q := TimeGroup.map q.proj
  have hQ : IsQuotientMap Q :=
    let h := TimePreserving.map q.proj
    h.isQuotientMap (h.surjective q.proj_surjective)
  let u (y : TimeGroup q.G) := sSup (f '' (Q ⁻¹' {y}))
  let f' (z : TimeGroup K) (g : K) := f (z.1, g * z.2)
  have hK := q.isClosed_kernel.isCompact
  have e (z : TimeGroup K) : u (Q z) = sSup (f' z '' (q.kernel : Set K)) := by
    apply congrArg sSup
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      change Q y = Q z at hy
      have e : y.1 = z.1 := by have := congrArg Prod.fst hy; exact this
      exact ⟨y.2 / z.2, (q.proj_eq _ _).mp (congrArg Prod.snd hy), by simp [f', ← e]⟩
    · rintro _ ⟨g, hg, rfl⟩
      refine ⟨_, ?_, rfl⟩
      change Q _ = Q _
      apply Prod.ext
      · rfl
      change q.proj (g * z.2) = q.proj z.2
      rw [map_mul, (q.proj_eq_one _).mpr hg, one_mul]
  have hcpt (z : TimeGroup K) : IsCompact (f' z '' (q.kernel : Set K)) :=
    hK.image (hf.comp (continuous_const.prodMk (continuous_id.mul continuous_const)))
  have hmem (z : TimeGroup K) :
      ∃ g ∈ q.kernel, f (z.1, g * z.2) = u (Q z) := by
    rw [e]
    exact (hcpt z).sSup_mem (Nonempty.image _ ⟨1, q.kernel.one_mem⟩)
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · rw [hQ.continuous_iff]
    simp_rw [Function.comp_def, e]
    exact hK.continuous_sSup (hf.comp
      (continuous_fst.fst.prodMk (continuous_snd.mul continuous_fst.snd)))
  · obtain ⟨C,hC⟩ := exists_time_bound hc
    apply compactSupport_of_time_bound (C := C)
    rintro y
    obtain ⟨z,rfl⟩ := hQ.surjective y
    obtain ⟨g, -, hg⟩ := hmem z
    rw [← hg]
    exact hC _
  · intro z
    rw [e]
    exact le_csSup (hcpt z).bddAbove ⟨1, q.kernel.one_mem, by simp [f']⟩
  · exact fun z => (hmem z).imp fun _ h => ⟨h.1, h.2.symm⟩

private lemma bound_test (q : LieQuotient K) (h : HorizonLaw (fun p => (ν p).map q.proj))
    {f : TimeGroup K → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {u : TimeGroup q.G → ℝ} (hu : Continuous u) (hs : HasCompactSupport u)
    (he : ∀ z, f z ≤ u (TimeGroup.map q.proj z)) {a : ℝ}
    (ha : (∫ z, u (TimeGroup.map q.proj z) ∂kappa K) < a) :
    ∀ᶠ y in atTop, horizonSum ν f y < a := by
  have hp := kappa_preserving q.proj q.proj_surjective
  rw [← integral_map hp.measurable.aemeasurable hu.aestronglyMeasurable, hp.map_eq] at ha
  filter_upwards [(h u hu hs).eventually (gt_mem_nhds ha)] with y hy
  refine lt_of_le_of_lt ?_ hy
  refine hasSum_le (fun p => ?_) (hasSum_horizonTerm hc y) (hasSum_horizonTerm hs y)
  unfold horizonTerm
  refine mul_le_mul_of_nonneg_left ?_ (deltaPrime_pos _).le
  have huf (t) : Continuous fun g => u (t,g) :=
    hu.comp (continuous_const.prodMk continuous_id)
  rw [integral_map (map_continuous q.proj).measurable.aemeasurable (huf _).aestronglyMeasurable]
  apply integral_mono
  · exact (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((huf _).comp q.proj.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact fun g => he (_,g)

private lemma bound_seq (q : ℕ → LieQuotient K)
    (hq : ∀ U ∈ 𝓝 (1 : K), ∀ᶠ n in atTop, ((q n).kernel : Set K) ⊆ U)
    (h : ∀ n, HorizonLaw (fun p => (ν p).map (q n).proj))
    {f : TimeGroup K → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {a : ℝ} (ha : (∫ z, f z ∂kappa K) < a) :
    ∀ᶠ y in atTop, horizonSum ν f y < a := by
  choose u hu hs he hm using fun (r : LieQuotient K) => upper r hf hc
  let F (r : LieQuotient K) (z : TimeGroup K) := u r (TimeGroup.map r.proj z)
  have hF (r) : Continuous (F r) := (hu r).comp (map_continuous _)
  have int : Integrable (F ⊥) (kappa K) := by
    obtain ⟨C,hC⟩ := exists_time_bound (hs ⊥)
    exact (hF ⊥).integrable_of_hasCompactSupport
      (compactSupport_of_time_bound (C := C) fun z => hC (TimeGroup.map _ z))
  have hb : Tendsto (fun n => ∫ z, F (q n) z ∂kappa K) atTop
      (𝓝 (∫ z, f z ∂kappa K)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => |f z| + |F ⊥ z|)
      (fun _ => (hF _).aestronglyMeasurable)
      ((hf.integrable_of_hasCompactSupport hc).abs.add int.abs) ?_ ?_
    · intro n
      refine Eventually.of_forall fun z => ?_
      have hub : F (q n) z ≤ F ⊥ z := by
        obtain ⟨g, -, hg⟩ := hm (q n) z
        have e : TimeGroup.map (⊥ : LieQuotient K).proj (z.1, g * z.2) =
            TimeGroup.map (⊥ : LieQuotient K).proj z := by
          apply Prod.ext
          · rfl
          · exact ((⊥ : LieQuotient K).proj_eq _ _).mpr (by simp)
        dsimp only [F]
        rw [hg, ← e]
        exact he ⊥ _
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(neg_le_neg (le_add_of_nonneg_right (abs_nonneg _))).trans
        ((neg_abs_le _).trans (he _ _)),
        hub.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
    · refine Eventually.of_forall fun z => ?_
      choose g hg hg' using fun n => hm (q n) z
      have tg : Tendsto g atTop (𝓝 1) := fun U hU => (hq U hU).mono fun n hn => hn (hg n)
      have tz : Tendsto (fun n => (z.1, g n * z.2)) atTop (𝓝 z) :=
        tendsto_const_nhds.prodMk_nhds (by simpa using tg.mul_const z.2)
      exact ((hf.tendsto _).comp tz).congr (fun n => (hg' n).symm)
  obtain ⟨n,hn⟩ := (hb.eventually (gt_mem_nhds ha)).exists
  exact bound_test _ (h n) hf hc (hu _) (hs _) (he _) hn

/-- If the projected measures obey the horizon law at levels with kernel tending
to trivial, then the measures themselves obey the horizon law. -/
theorem horizonLaw_lift (q : ℕ → LieQuotient K)
    (hq : ∀ U ∈ 𝓝 (1 : K), ∀ᶠ n in atTop, ((q n).kernel : Set K) ⊆ U)
    (h : ∀ n, HorizonLaw (fun p => (ν p).map (q n).proj)) :
    HorizonLaw ν := by
  intro f hf hc
  refine tendsto_order.2 ⟨fun a ha => ?_, fun _ => bound_seq q hq h hf hc⟩
  have han : (∫ z, -f z ∂kappa K) < -a := by rwa [integral_neg, neg_lt_neg_iff]
  filter_upwards [bound_seq q hq h hf.neg hc.neg han] with y hy
  simpa [horizonSum, integral_neg, tsum_neg] using hy

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
