module

public import OAI.NumberTheory.Langlands.Riesz
public import OAI.NumberTheory.Langlands.TimeGroup.Cylinder
public import OAI.NumberTheory.Langlands.TimeGroup.Measure
import OAI.NumberTheory.Langlands.CylExtend
import OAI.LieTheory.Langlands.Prod

/-!
# Lifting compatible measures off the identity

Use cylindrical tests and Riesz extension/representation.
-/

open Filter Function MeasureTheory Set

public section

namespace OAI.NumberTheory.Langlands.TimeGroup

/-- Extend compatible functionals at levels. -/
theorem extend_from_levels {X I : Type*} [Preorder I] [IsDirectedOrder I]
    {Y : I → Type*} (π : ∀ i, X → Y i) (s : ∀ {i j}, i ≤ j → Y j → Y i)
    (comp : ∀ {i j} (h : i ≤ j) x, s h (π j x) = π i x) (surj : ∀ i, Surjective (π i))
    {E F : Type*} [Nonempty F] (P : ∀ i, (Y i → E) → Prop) (L : ∀ i, (Y i → E) → F)
    (compat : ∀ {i j} (h : i ≤ j) g, P i g → L j (g ∘ s h) = L i g) :
    ∃ D : (X → E) → F, ∀ i g, P i g → D (g ∘ π i) = L i g := by
  let S (f : X → E) (y : F) := ∀ i g, P i g → g ∘ π i = f → y = L i g
  refine ⟨fun f => Classical.epsilon (S f), fun i g hg =>
    (Classical.epsilon_spec (p := S (g ∘ π i)) ?_) i g hg rfl⟩
  refine ⟨L i g, fun j g' hg' e => ?_⟩
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  rw [← compat hik _ hg, ← compat hjk _ hg']
  apply congrArg
  funext y
  obtain ⟨x, rfl⟩ := surj k y
  simpa only [comp_apply, comp] using congrFun e.symm x

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K]

theorem testsOffOne : TestsOffOne (fun f : TimeGroup K → ℝ => CylTest f ∧ 1 ∉ tsupport f) where
  continuous h := h.1.continuous
  compact h := h.1.hasCompactSupport
  away h := h.2
  bump hc ho hu h := by
    obtain ⟨f, hf, hs, hi, he⟩ := exists_cylTest_bump hc (ho.mem_nhdsSet.mpr h)
    exact ⟨f, ⟨hf, fun h => hu (hs h)⟩, hi, fun x hx =>
      show x ∈ {z | f z = 1} from mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp he x hx), hs⟩

variable [MeasurableSpace K] [BorelSpace K]

theorem measure_ext [SecondCountableTopology K]
    {μ ν : Measure (TimeGroup K)} (hm : FiniteOffOne μ) (hn : FiniteOffOne ν)
    (h : ∀ f : TimeGroup K → ℝ, CylTest f → 1 ∉ tsupport f →
      ∫ x, f x ∂μ = ∫ x, f x ∂ν) :
    μ = ν :=
  hm.ext_of_integral hn testsOffOne fun f hf => h f hf.1 hf.2

omit [MeasurableSpace K] [BorelSpace K] in
theorem exists_image_off {S : Set (TimeGroup K)} (hc : IsCompact S) (hn : 1 ∉ S) :
    ∃ q : LieQuotient K, 1 ∉ map q.proj '' S := by
  obtain ⟨q, V, -, hs, h⟩ := basis_nhdsSet hc
    (isClosed_singleton.isOpen_compl.mem_nhdsSet.mpr (subset_compl_singleton_iff.mpr hn))
  refine ⟨q, fun he => ?_⟩
  have : 1 ∈ map q.proj ⁻¹' V := by simpa using hs he
  exact h this rfl

theorem finiteOffOne_of_projections {μ : Measure (TimeGroup K)}
    (h₁ : μ {1} = 0) (h : ∀ q : LieQuotient K, FiniteOffOne (mapOffOne (map q.proj) μ)) :
    FiniteOffOne μ where
  zero := h₁
  lt_top hc hn := by
    obtain ⟨q, hq⟩ := exists_image_off hc hn
    have hp := map_continuous (map q.proj)
    have ht := (h q).lt_top (hc.image hp) hq
    rw [mapOffOne_apply hp.measurable (hc.image hp).measurableSet hq] at ht
    exact lt_of_le_of_lt (measure_mono (subset_preimage_image ..)) ht

theorem measure_ext_proj [SecondCountableTopology K]
    {μ ν : Measure (TimeGroup K)} (hm : FiniteOffOne μ) (hn : ν {1} = 0)
    (h : ∀ q : LieQuotient K, mapOffOne (map q.proj) μ = mapOffOne (map q.proj) ν) :
    μ = ν := by
  refine measure_ext hm (finiteOffOne_of_projections hn ?_) ?_
  · intro q
    rw [← h]
    exact hm.push (isProperMap_map _) (map_one _)
  intro f hf ho
  obtain ⟨q, g, hg, rfl⟩ := hf.eventually.exists
  rw [tsupport_proj, mem_preimage, map_one] at ho
  have e (v : Measure (TimeGroup K)) :=
    integral_mapOffOne (μ := v) (map_continuous (map q.proj)).measurable
      hg.smooth.continuous.aestronglyMeasurable (image_eq_zero_of_notMem_tsupport ho)
  simp only [comp_apply, ← e, h]

/-- Lift a compatible family of measures from Lie levels. For uniqueness under second
countability see `measure_ext_proj`. -/
theorem exists_measure_lift (ν : ∀ q : LieQuotient K, Measure (TimeGroup q.G))
    (hν : ∀ q, FiniteOffOne (ν q))
    (compat : ∀ {q r : LieQuotient K} (h : q ≤ r),
      mapOffOne (map (LieQuotient.projOfLE h)) (ν r) = ν q) :
    ∃ μ : Measure (TimeGroup K), FiniteOffOne μ ∧ ∀ q, mapOffOne (map q.proj) μ = ν q := by
  let P (f : TimeGroup K → ℝ) := CylTest f ∧ 1 ∉ tsupport f
  have iff (q : LieQuotient K) (g : TimeGroup q.G → ℝ) :
      P (g ∘ map q.proj) ↔ IsGroupTest g ∧ 1 ∉ tsupport g := by
    simp only [P, cylTest_map_iff _ q.proj_surjective, tsupport_proj, mem_preimage, map_one]
  have int (q : LieQuotient K) {g : TimeGroup q.G → ℝ} (hg : P (g ∘ map q.proj)) :
      Integrable g (ν q) := by
    obtain ⟨ht, ho⟩ := (iff _ _).mp hg
    exact (hν q).integrable ht.smooth.continuous ht.hasCompactSupport ho
  obtain ⟨L, hL⟩ := extend_from_levels (fun q : LieQuotient K => map q.proj)
    (fun h => map (LieQuotient.projOfLE h)) (fun h x =>
      Prod.ext rfl (LieQuotient.projOfLE_proj h _))
    (fun q => map_surjective q.proj_surjective)
    (fun q g => P (g ∘ map q.proj)) (fun q g => ∫ x, g x ∂ν q) (by
      intro q r h g hg
      obtain ⟨ht, ho⟩ := (iff _ _).mp hg
      rw [← compat h, integral_mapOffOne (map_continuous _).measurable
        ht.smooth.continuous.aestronglyMeasurable (image_eq_zero_of_notMem_tsupport ho)]
      rfl)
  have pa {f g} (hf : P f) (hg : P g) : P (f + g) :=
    ⟨hf.1.add hg.1, fun h => (tsupport_add f g h).elim hf.2 hg.2⟩
  have ps (c : ℝ) {f} (hf : P f) : P (c • f) :=
    ⟨hf.1.const_smul c, fun h => hf.2 (tsupport_smul_subset_right (fun _ => c) f h)⟩
  obtain ⟨μ, hm, he⟩ := (testsOffOne : TestsOffOne P).exists_measure
    ⟨cylTest_zero, by simp⟩ pa (fun c _ _ => ps c) L (by
      intro f g hf hg
      obtain ⟨q, ⟨u, -, rfl⟩, v, -, rfl⟩ := (hf.1.eventually.and hg.1.eventually).exists
      rw [hL q u hf, hL q v hg]
      exact (hL q (u + v) (pa hf hg)).trans (integral_add (int q hf) (int q hg))) (by
      intro c f _ hf
      obtain ⟨q, u, -, rfl⟩ := hf.1.eventually.exists
      rw [hL q u hf]
      exact (hL q (c • u) (ps c hf)).trans (integral_const_mul ..)) (by
      intro f g hf hg h
      obtain ⟨q, ⟨u, -, rfl⟩, v, -, rfl⟩ := (hf.1.eventually.and hg.1.eventually).exists
      rw [hL q u hf, hL q v hg]
      refine integral_mono (int q hf) (int q hg) ?_
      intro y
      obtain ⟨x, rfl⟩ := map_surjective q.proj_surjective y
      exact h x)
  refine ⟨μ, hm, fun q =>
    measure_ext (hm.push (isProperMap_map _) (map_one _)) (hν q) fun g hg ho => ?_⟩
  have hp : P (g ∘ map q.proj) :=
    ⟨hg.comp_map q.proj, by simpa only [tsupport_proj, mem_preimage, map_one]⟩
  rw [integral_mapOffOne (map_continuous _).measurable
    hg.continuous.aestronglyMeasurable (image_eq_zero_of_notMem_tsupport ho)]
  exact (he _ hp).trans (hL _ _ hp)

end OAI.NumberTheory.Langlands.TimeGroup
