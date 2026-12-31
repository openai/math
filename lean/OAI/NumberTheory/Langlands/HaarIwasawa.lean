module

public import OAI.NumberTheory.Langlands.HaarTransform

/-!
# Iwasawa and cell integration
-/

public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure Topology TopologicalSpace
open scoped ENNReal NNReal

open Filter

private lemma exists_good_point {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ≥0∞} (hf : Measurable f) (h₀ : 0 < ∫⁻ x, f x ∂μ)
    (h₁ : (∫⁻ x, f x ∂μ) < ⊤) {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∃ x, P x ∧ f x ≠ 0 ∧ f x ≠ ⊤ := by
  by_contra! h
  apply h₀.ne'
  rw [lintegral_eq_zero_iff hf]
  filter_upwards [hP, ae_lt_top hf h₁.ne] with x hp hx
  exact not_ne_iff.mp (fun hn ↦ hx.ne (h x hp hn))

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [LocallyCompactSpace P] [SecondCountableTopology P] [T2Space P]
  [MeasurableSpace P] [BorelSpace P]
  {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [LocallyCompactSpace K] [SecondCountableTopology K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]

variable {i : P →* G} {j : K →* G}
  {dg : Measure G} [IsHaarMeasure dg]
  {dp : Measure P} [IsHaarMeasure dp]
  {dk : Measure K} [IsHaarMeasure dk]

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [IsTopologicalGroup P] [LocallyCompactSpace P] [SecondCountableTopology P] [T2Space P]
  [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology K] [T2Space K] in
open scoped Pointwise in
private lemma exists_cutoff_cell
    (hi : IsClosedEmbedding i) (hj : Continuous j)
    (hs : IsCompact (j ⁻¹' Set.range i)) (dk : Measure K) [IsHaarMeasure dk] :
    ∃ w : G → ℝ≥0∞, Measurable w ∧
      (∀ p g, w (i p * g) = w g) ∧
      (∀ p k, (∫⁻ x, w (i p * j k * j x) ∂dk) = 1) := by
  obtain ⟨D, hD, hn⟩ := exists_compact_mem_nhds (1 : K)
  let L := Set.range i * (j '' D)
  have hL : IsClosed L := hi.isClosed_range.mul_right_of_isCompact (hD.image hj)
  let a := dk (j ⁻¹' L)
  have pos : 0 < a := lt_of_lt_of_le (measure_pos_of_mem_nhds dk hn)
    (measure_mono fun x hx ↦ ⟨_, ⟨1, rfl⟩, _, ⟨x, hx, rfl⟩, by simp⟩)
  have top : a < ⊤ := by
    refine lt_of_le_of_lt (measure_mono ?_) (hs.mul hD).measure_lt_top
    rintro x ⟨_, ⟨p, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩
    have hy' : x * y⁻¹ ∈ j ⁻¹' Set.range i := ⟨p, by rw [map_mul, map_inv, ← h]; simp⟩
    exact ⟨_, hy', _, hy, inv_mul_cancel_right ..⟩
  let w := L.indicator (fun _ ↦ a⁻¹)
  have inv (p : P) (g : G) : w (i p * g) = w g := by
    have f y x : x ∈ L → i y * x ∈ L := by
      rintro ⟨_, ⟨q, rfl⟩, z, hz, rfl⟩
      exact ⟨_, ⟨y * q, rfl⟩, z, hz, by simp [mul_assoc]⟩
    have : i p * g ∈ L ↔ g ∈ L :=
      ⟨fun h ↦ by simpa using f p⁻¹ _ h, f p g⟩
    by_cases hg : g ∈ L
    · simp [w, hg, this.mpr hg]
    · simp [w, hg, this.not.mpr hg]
  refine ⟨w, measurable_const.indicator hL.measurableSet,
    inv, ?_⟩
  intro p k
  simp_rw [mul_assoc, inv, ← map_mul]
  refine (lintegral_mul_left_eq_self (fun x ↦ w (j x)) k).trans ?_
  change (∫⁻ x, (j ⁻¹' L).indicator (fun _ ↦ a⁻¹) x ∂dk) = _
  rw [lintegral_indicator (hj.measurable hL.measurableSet), setLIntegral_const]
  exact ENNReal.inv_mul_cancel pos.ne' top.ne

private lemma crossover
    (hi : IsClosedEmbedding i) (hj : Continuous j)
    (hm : ∀ k, modularCharacter (j k) = modularCharacter k)
    {ν : Measure G} [SFinite ν] (hq : IsQHaar i dp dg ν)
    {w : G → ℝ≥0∞} (hw : Measurable w) (wi : ∀ p g, w (i p * g) = w g)
    (wavg : ∀ᵐ g ∂ν, (∫⁻ k, w (g * j k) ∂dk) = 1)
    {F : G → ℝ≥0∞} (hF : Measurable F) (he : QEquivariant i F) :
    ∫⁻ g, F g ∂ν = ∫⁻ g, w g * (∫⁻ k, F (g * j k) ∂dk) ∂ν := by
  have jm := hj.measurable
  calc
    _ = ∫⁻ g, ∫⁻ k, w (g * j k) * F g ∂dk ∂ν := by
      refine lintegral_congr_ae (wavg.mono ?_)
      intro g hg
      dsimp
      rw [lintegral_mul_const, hg, one_mul]
      exact hw.comp (measurable_const.mul jm)
    _ = ∫⁻ k, ∫⁻ g, w g * (modularCharacter k • F (g * j k⁻¹)) ∂ν ∂dk := by
      rw [lintegral_lintegral_swap]
      · apply lintegral_congr
        intro k
        have mt : Measurable fun g ↦ w g * F (g * j k⁻¹) :=
          hw.mul (hF.comp (measurable_id'.mul_const _))
        have et : QEquivariant i (fun g ↦ w g * F (g * j k⁻¹)) := by
          intro p g
          dsimp
          rw [wi, mul_assoc, he, mul_smul_comm]
        simpa only [map_inv, mul_inv_cancel_right, hm, mul_smul_comm] using
          (hq.right hi mt.stronglyMeasurable et (j k)).lintegral_eq
      · exact ((hw.comp (measurable_fst.mul (jm.comp measurable_snd))).mul
          (hF.comp measurable_fst)).aemeasurable
    _ = _ := by
      rw [lintegral_lintegral_swap]
      · apply lintegral_congr
        intro g
        have u : Measurable fun k ↦ F (g * j k) := hF.comp (measurable_const.mul jm)
        rw [lintegral_const_mul, lintegral_inv_mod u]
        exact continuous_modularCharacter.measurable.smul (u.comp measurable_inv)
      · exact ((hw.comp measurable_snd).mul
          ((continuous_modularCharacter.measurable.comp measurable_fst).smul
            (hF.comp (measurable_snd.mul (jm.comp measurable_fst.inv))))).aemeasurable

private lemma ray {X T : Type*} [MeasurableSpace X] {μ : Measure X} (good : T → Prop)
    (A B : T → ℝ≥0∞) (F : T → X → ℝ≥0∞)
    (hm : ∀ t, good t → Measurable (F t))
    (hint : ∀ t, good t → A t = ∫⁻ x, F t x ∂μ)
    (hray : ∀ᵐ x ∂μ, ∃ r, ∀ t, good t → F t x = r * B t)
    (hne : ∃ t, good t ∧ 0 < A t ∧ A t < ⊤) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ t, good t → c • A t = B t := by
  obtain ⟨s, hs, ha, ha'⟩ := hne
  obtain ⟨x, ⟨r, hr⟩, hx, hx'⟩ := exists_good_point (hm s hs)
    (lt_of_lt_of_eq ha (hint s hs)) ((hint s hs).symm.trans_lt ha') hray
  rw [hr s hs, mul_ne_zero_iff] at hx
  rw [hr s hs] at hx'
  have hb : B s ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top hx.1] at hx'
    contradiction
  let c := (A s)⁻¹ * B s
  have c₀ : c ≠ 0 := mul_ne_zero (by simpa using ha'.ne) hx.2
  have ct : c ≠ ⊤ := ENNReal.mul_ne_top (by simpa using ha.ne') hb
  refine ⟨c.toNNReal, ?_, ?_⟩
  · rw [← ENNReal.coe_pos, ENNReal.coe_toNNReal ct]
    exact pos_iff_ne_zero.mpr c₀
  intro t ht
  have cross : B s * A t = A s * B t := by
    rw [hint t ht, hint s hs, ← lintegral_const_mul _ (hm t ht),
      ← lintegral_mul_const _ (hm s hs)]
    apply lintegral_congr_ae
    filter_upwards [hray] with y hy
    obtain ⟨d, hd⟩ := hy
    rw [hd t ht, hd s hs]
    ac_rfl
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal ct]
  unfold c
  rw [mul_assoc, cross, ← mul_assoc, ENNReal.inv_mul_cancel ha.ne' ha'.ne, one_mul]

variable (dg dp dk)

/-- A conull product with compact stabilizer and compatible modular characters gives
quotient integration by Haar measure on the second factor (up to a normalization). -/
theorem exists_isQHaar_conull
    (hi : IsClosedEmbedding i) (hj : Continuous j)
    (hc : ∀ᵐ g ∂dg, ∃ p k, g = i p * j k)
    (hs : IsCompact (j ⁻¹' Set.range i))
    (hm : ∀ k, modularCharacter (j k) = modularCharacter k) :
    ∃ c : ℝ≥0, 0 < c ∧ IsQHaar i dp (c • dg) (dk.map j) := by
  let ν := qHaar i dp dg
  have hq : IsQHaar i dp dg ν := isQHaar_qHaar hi dp dg
  have hc' : ∀ᵐ g ∂ν, ∃ p k, g = i p * j k := by
    simpa [ν, ae_qHaar hi] using hc
  obtain ⟨w, hw, wi, hw'⟩ := exists_cutoff_cell hi hj hs dk
  have wavg : ∀ᵐ g ∂ν, (∫⁻ k, w (g * j k) ∂dk) = 1 := by
    filter_upwards [hc'] with g hg
    obtain ⟨p, k, rfl⟩ := hg
    exact hw' p k
  let A (f : G → ℝ≥0∞) := ∫⁻ g, f g ∂dg
  let F (f : G → ℝ≥0∞) g := ∫⁻ p, f (i p * g) ∂dp
  let B f := ∫⁻ k, F f (j k) ∂dk
  let J f g := w g * ∫⁻ k, F f (g * j k) ∂dk
  have m f (hf : Measurable f) : Measurable (F f) :=
    Measurable.lintegral_prod_right (hf.comp
      ((hi.continuous.measurable.comp measurable_snd).mul measurable_fst))
  have e f : QEquivariant i (F f) := qEquivariant_lintegral f
  suffices ∃ c : ℝ≥0, 0 < c ∧ ∀ f, Measurable f → c • A f = B f by
    obtain ⟨c, hpos, hab⟩ := this
    refine ⟨c, hpos, ⟨?_⟩⟩
    intro f hf
    change (∫⁻ g, f g ∂c • dg) = ∫⁻ g, F f g ∂dk.map j
    rw [lintegral_smul_measure, lintegral_map (m f hf) hj.measurable]
    exact hab f hf
  apply ray (μ := ν) Measurable A B J
  · intro f hf
    unfold J
    apply hw.mul
    exact Measurable.lintegral_prod_right ((m f hf).comp
      (measurable_fst.mul (hj.measurable.comp measurable_snd)))
  · intro f hf
    exact (hq.lintegral hf).trans
      (crossover hi hj hm hq hw wi wavg (m f hf) (e f))
  · filter_upwards [hc'] with g hg
    obtain ⟨p, k, rfl⟩ := hg
    refine ⟨w (i p * j k) * modularCharacter p, ?_⟩
    intro f hf
    unfold J B
    rw [mul_assoc (w _)]
    congr 1
    rw [← lintegral_mul_left_eq_self (fun x ↦ F f (j x)) k,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply lintegral_congr
    intro x
    rw [mul_assoc, e f, map_mul]
    rfl
  · obtain ⟨C, hC, hn⟩ := exists_compact_mem_nhds (1 : G)
    refine ⟨C.indicator (fun _ ↦ 1), measurable_const.indicator hC.measurableSet, ?_⟩
    unfold A
    rw [lintegral_indicator hC.measurableSet, setLIntegral_const, one_mul]
    exact ⟨measure_pos_of_mem_nhds dg hn, hC.measure_lt_top⟩

/-- Iwasawa integration. -/
theorem exists_isQHaar_compact [CompactSpace K]
    (hi : IsClosedEmbedding i) (hj : Continuous j)
    (hc : ∀ g, ∃ p k, g = i p * j k) :
    ∃ c : ℝ≥0, 0 < c ∧ IsQHaar i dp (c • dg) (dk.map j) := by
  refine exists_isQHaar_conull dg dp dk hi hj (ae_of_all _ hc)
    ((hi.isClosed_range.preimage hj).isCompact) ?_
  intro k
  rw [modularCharacter_of_compact j.range (isCompact_range hj) ⟨k, rfl⟩,
      Unimodular.mod_eq_one]

/-- Integration on a conull cell in a unimodular group. -/
theorem exists_isQHaar_cell [Unimodular G] [Unimodular K]
    (hi : IsClosedEmbedding i) (hj : Continuous j)
    (hc : ∀ᵐ g ∂dg, ∃ p k, g = i p * j k)
    (hinj : Function.Injective (fun x : P × K ↦ i x.1 * j x.2)) :
    ∃ c : ℝ≥0, 0 < c ∧ IsQHaar i dp (c • dg) (dk.map j) := by
  refine exists_isQHaar_conull dg dp dk hi hj hc ?_ (by simp)
  suffices j ⁻¹' Set.range i = {1} by rw [this]; exact isCompact_singleton
  ext k
  constructor
  · rintro ⟨p, hp⟩
    have e : ((1 : P), k) = (p, 1) := hinj (by simpa using hp.symm)
    exact congrArg Prod.snd e
  · rintro (rfl : k = 1)
    exact ⟨1, by simp⟩

end OAI.NumberTheory.Langlands
