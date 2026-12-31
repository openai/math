module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin

/-!
# Balanced pairs of scalar contact tests
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin

open _root_.MeasureTheory Set Filter
open scoped ENNReal

public structure Test (f : Z → ℝ) : Prop where
  cont : Continuous f
  compact : HasCompactSupport f
  off : 1 ∉ tsupport f
  nonneg : ∀ z, 0 ≤ f z

@[expose] public def val (f : Z → ℝ) (w) := ∫ z, f z ∂(signal w)

namespace Test

variable {f g : Z → ℝ} {U : Set Z}

lemma integ (hf : Test f) (w) : Integrable f (signal w) :=
  (finite w).integrable hf.cont hf.compact hf.off

public theorem ofReal_val (hf : Test f) (w) :
    ENNReal.ofReal (val f w) = ∫⁻ z, ENNReal.ofReal (f z) ∂(signal w) :=
  ofReal_integral_eq_lintegral_ofReal (hf.integ _) (Eventually.of_forall hf.nonneg)

lemma val_nonneg (hf : Test f) (w) : 0 ≤ val f w := integral_nonneg hf.nonneg

lemma val_add (hf : Test f) (hg : Test g) (w) : val (f + g) w = val f w + val g w :=
  integral_add (hf.integ _) (hg.integ _)

lemma val_smul (c : ℝ) (f : Z → ℝ) (w) : val (c • f) w = c * val f w :=
  integral_const_mul c f

lemma val_zero (hf : tsupport f ⊆ U) {w}
    (hd : Disjoint U (signal w).support) : val f w = 0 := by
  have h : f =ᵐ[signal w] 0 := by
    filter_upwards [Measure.support_mem_ae] with z hz
    by_contra he
    exact disjoint_left.mp hd (hf (subset_closure he)) hz
  exact (integral_congr_ae h).trans (integral_zero ..)

structure On (f : Z → ℝ) (U : Set Z) : Prop extends Test f where
  sub : tsupport f ⊆ U

lemma On.add (hf : On f U) (hg : On g U) : On (f + g) U where
  cont := hf.cont.add hg.cont
  compact := hf.compact.add hg.compact
  off h := (tsupport_add f g h).elim hf.off hg.off
  nonneg z := add_nonneg (hf.nonneg z) (hg.nonneg z)
  sub := (tsupport_add f g).trans (union_subset hf.sub hg.sub)

lemma On.smul (hf : On f U) {c : ℝ} (hc : 0 ≤ c) : On (c • f) U := by
  have hs : tsupport (c • f) ⊆ tsupport f := by
    apply closure_mono
    simp [Function.support]
  exact {
    cont := hf.cont.const_smul _
    compact := hf.compact.of_isClosed_subset (isClosed_tsupport _) hs
    off := fun h => hf.off (hs h)
    nonneg := fun z => mul_nonneg hc (hf.nonneg z)
    sub := hs.trans hf.sub }

lemma On.mono (hf : On f U) {V} (h : U ⊆ V) : On f V :=
  ⟨hf.toTest, hf.sub.trans h⟩

lemma bump (hU : IsOpen U) (h1 : 1 ∉ U) {K} (hc : IsCompact K) (hK : K ⊆ U) :
    ∃ f, On f U ∧ EqOn f 1 K ∧ ∀ z, f z ≤ 1 := by
  obtain ⟨f,he,hc',hs,h⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hc hU hK
  exact ⟨f, ⟨⟨f.continuous,hc',fun hx => h1 (hs hx),fun z => (h z).1⟩,hs⟩,
    he, fun z => (h z).2⟩

lemma small_arch (hU : IsOpen U) (h1 : 1 ∉ U) {z} (hz : z ∈ U) {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ V ⊆ U, IsOpen V ∧ z ∈ V ∧ signal none V < r := by
  obtain ⟨K,hc,hz',hs⟩ := exists_compact_subset hU hz
  have : IsFiniteMeasure ((signal none).restrict K) :=
    isFiniteMeasure_restrict.mpr ((finite none).lt_top hc fun h => h1 (hs h)).ne
  obtain ⟨V,hs',ho,hv⟩ := Set.exists_isOpen_lt_of_lt {z} r
    (show (signal none).restrict K {z} < _ by simp [hr])
  rw [Measure.restrict_apply ho.measurableSet] at hv
  exact ⟨V ∩ interior K, inter_subset_right.trans (interior_subset.trans hs),
    ho.inter isOpen_interior, ⟨hs' rfl, hz'⟩,
    (measure_mono (inter_subset_inter_right V interior_subset)).trans_lt hv⟩

lemma rich_prime {w z} (hU : IsOpen U) (h1 : 1 ∉ U) (hz : z ∈ U)
    (hm : 0 < signal w {z}) :
    ∃ f, On f U ∧ val f none < val f w := by
  obtain ⟨V,hs,ho,hz',hv⟩ := small_arch hU h1 hz hm
  obtain ⟨f,hf,he,hle⟩ := bump ho (fun h => h1 (hs h)) isCompact_singleton
    (singleton_subset_iff.mpr hz')
  refine ⟨f,hf.mono hs,lt_of_not_ge fun hc => hv.not_ge ?_⟩
  refine le_trans ?_ ((ENNReal.ofReal_le_ofReal hc).trans ?_)
  · rw [hf.ofReal_val, ← lintegral_indicator_one (measurableSet_singleton z)]
    apply lintegral_mono
    intro y
    by_cases hy : y = z
    · subst y
      simp [show f z = 1 from he rfl]
    · simp [hy]
  · rw [hf.ofReal_val, ← lintegral_indicator_one ho.measurableSet]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ V
    · simpa [hy] using ENNReal.ofReal_le_ofReal (hle y)
    · have : f y = 0 := by_contra fun h => hy (hf.sub (subset_closure h))
      simp [hy,this]

lemma target (v) {s : ℝ} (hs : 0 < s) :
    ∃ U, IsOpen U ∧ 1 ∉ U ∧
      (∀ p, some p ≠ v → Disjoint U (signal (some p)).support) ∧
      ∃ f, On f U ∧ val f v = s ∧ val f none = s := by
  obtain ⟨U,hU,h1,⟨z,hz⟩,hd,-⟩ := open_cell none
  obtain ⟨g,hg,he,-⟩ := bump hU h1 isCompact_singleton (singleton_subset_iff.mpr hz)
  have hga : 0 < val g none :=
    integral_pos_of_integrable_nonneg_nonzero hg.cont (hg.integ _) hg.nonneg
      ((show g z = 1 from he rfl).trans_ne one_ne_zero)
  cases v with
  | none =>
    have h := (val_smul (s / val g none) g none).trans (div_mul_cancel₀ s hga.ne')
    exact ⟨U,hU,h1,hd,_,hg.smul (div_pos hs hga).le,h,h⟩
  | some p =>
    have hgp : val g (some p) = 0 := val_zero hg.sub (hd p (by simp))
    obtain ⟨V,hV,hV1,-,hd',hm⟩ := open_cell (some p)
    obtain ⟨y,hy,hy'⟩ := hm (by simp)
    obtain ⟨f,hf,hlt⟩ := rich_prime hV hV1 hy hy'
    have hp := (hf.val_nonneg _).trans_lt hlt
    refine ⟨U ∪ V, hU.union hV,fun h => h.elim h1 hV1,
      fun q h => (hd q (by simp)).union_left (hd' q h), ?_⟩
    let a := s / val f (some p)
    have ha : 0 < a := div_pos hs hp
    have hap : a * val f (some p) = s := div_mul_cancel₀ _ hp.ne'
    let b := (s - a * val f none) / val g none
    have hb : 0 < b := div_pos (sub_pos.mpr ((mul_lt_mul_of_pos_left hlt ha).trans_eq hap)) hga
    have hf' := (hf.smul ha.le).mono (subset_union_right (s := U))
    have hg' := (hg.smul hb.le).mono (subset_union_left (t := V))
    refine ⟨_,hf'.add hg',?_,?_⟩
    · rw [hf'.val_add hg'.toTest, val_smul, val_smul, hgp,mul_zero,add_zero,hap]
    · rw [hf'.val_add hg'.toTest, val_smul, val_smul]
      unfold b
      rw [div_mul_cancel₀ _ hga.ne']
      ring

end Test

public theorem balanced (v) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ f g, Test f ∧ Test g ∧
      (∀ z ∈ tsupport f, f z < g z) ∧
      (∀ w, w = v ∨ w = none → val f w = s) ∧
      (∀ w, val g w ≤ t) ∧
      (∀ w, w ≠ v → w ≠ none → val g w = 0) := by
  obtain ⟨U,hU,h1,hd,f,hf,hfv,hfa⟩ := Test.target v hs
  obtain ⟨b,hb,he,-⟩ := Test.bump hU h1 hf.compact hf.sub
  let r := 1 + val b v + val b none
  have hv := hb.val_nonneg v
  have ha := hb.val_nonneg none
  have hr : 0 < r := by dsimp [r]; linarith
  let c := (t - s) / r
  have hc : 0 < c := div_pos (by linarith) hr
  have hg := hf.add (hb.smul hc.le)
  have hf' (w) (h : w = v ∨ w = none) : val f w = s := by rcases h with rfl|rfl <;> assumption
  have hz (w) (h : w ≠ v) (h' : w ≠ none) : val (f + c • b) w = 0 := by
    cases w with
    | none => contradiction
    | some p => exact Test.val_zero hg.sub (hd p h)
  refine ⟨f,_,hf.toTest,hg.toTest,?_,hf',?_,hz⟩
  · intro z h
    simpa [show b z = 1 from he h] using hc
  · intro w
    by_cases h : w = v ∨ w = none
    · rw [hf.val_add (hb.smul hc.le).toTest,Test.val_smul,hf' w h]
      have hle : val b w ≤ r := by
        dsimp [r]
        rcases h with rfl|rfl <;> linarith
      have := mul_le_mul_of_nonneg_left hle hc.le
      rw [show c * r = t - s from div_mul_cancel₀ _ hr.ne'] at this
      linarith
    · rw [hz w (not_or.mp h).1 (not_or.mp h).2]
      exact hs.le.trans hst.le

end OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin
