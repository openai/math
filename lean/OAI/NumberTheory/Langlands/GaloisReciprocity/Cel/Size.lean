module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Lab

/-!
# Bounding and integrating signals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands

open ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace

variable {L : Lab}


variable {X Y : Type*}
  [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

lemma signal_le {f : X → E} (hf : Measurable f)
    {g : X → ℝ} (hg : IsSignal g) (h : ∀ x, ‖f x‖ ≤ g x) :
    IsSignal f where
  measurable := hf
  hasCompactSupport := hg.hasCompactSupport.mono
    (fun x hx => (lt_of_lt_of_le (norm_pos_iff.mpr hx) (h x)).ne')
  bdd := by
    obtain ⟨C,hC⟩ := hg.bdd
    exact ⟨C, fun x => (h x).trans ((le_abs_self _).trans (hC _))⟩

lemma shadow [T2Space X] [OpensMeasurableSpace X]
    {f : Y → E} (hf : IsSignal f) {p : Y → X} (hp : Continuous p) :
    ∃ g : X → ℝ, IsSignal g ∧ 0 ≤ g ∧ ∀ y, ‖f y‖ ≤ g (p y) := by
  let K := p '' tsupport f
  have k : IsCompact K := hf.hasCompactSupport.image hp
  obtain ⟨c,hc,he⟩ := hf.bdd_pos
  refine ⟨_,.indicator_const c k.measurableSet (by rwa [k.isClosed.closure_eq]),
    indicator_nonneg (fun _ _ => hc.le),fun y => ?_⟩
  by_cases hy : p y ∈ K
  · rw [indicator_of_mem hy]; exact he y
  · have : f y = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hy ⟨_,h,rfl⟩)
    simp [this,hy]

lemma integrate [T2Space X] [T2Space Y] [OpensMeasurableSpace Y]
    [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
    {f : X × Y → E} (hf : IsSignal f)
    (μ : Measure Y) [SFinite μ] [IsFiniteMeasureOnCompacts μ] :
    IsSignal (fun x => ∫ y, f (x,y) ∂μ) where
  measurable := hf.measurable.stronglyMeasurable.integral_prod_right'.measurable
  hasCompactSupport := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hf.hasCompactSupport.image continuous_fst) ?_
    intro x hx
    by_contra h
    have he (y) : f (x,y) = 0 := image_eq_zero_of_notMem_tsupport
      (fun hm => h ⟨_,hm,rfl⟩)
    exact hx (by simp [he])
  bdd := by
    obtain ⟨g,hg,_,e⟩ := shadow hf continuous_snd
    exact ⟨_, fun x => norm_integral_le_of_norm_le hg.integrable
      (ae_of_all _ (fun y => e (x,y)))⟩

lemma widen [T2Space X] [T2Space Y] [CompactSpace Y]
    {f : X → E} (hf : IsSignal f) : IsSignal (fun z : X × Y => f z.1) := by
  refine hf.comp measurable_fst
    (HasCompactSupport.of_support_subset_isCompact
      (hf.hasCompactSupport.prod isCompact_univ) ?_)
  exact fun _ h => ⟨subset_tsupport _ h, trivial⟩

lemma remask [T2Space X] [T2Space Y] [CompactSpace Y] [OpensMeasurableSpace X]
    {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    {f : X × Z → E} (hf : IsSignal f)
    {p : X × Y → Z} (hp : Measurable p) :
    IsSignal (fun z : X × Y => f (z.1,p z)) := by
  obtain ⟨g,hg,_,e⟩ := shadow hf continuous_fst
  exact signal_le (hf.measurable.comp (measurable_fst.prodMk hp)) (widen hg)
    (fun z => e (z.1,p z))

lemma line [T2Space X] [OpensMeasurableSpace X]
    {f : X × Y → E} (hf : IsSignal f) {p : X → Y} (hp : Measurable p) :
    IsSignal (fun x => f (x,p x)) := by
  obtain ⟨g,hg,_,e⟩ := shadow hf continuous_fst
  exact signal_le (hf.measurable.comp (measurable_id.prodMk hp)) hg (fun x => e (x,p x))

lemma turned [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    {f : X × Y → E} (hf : IsSignal f) : IsSignal (fun z : Y × X => f z.swap) :=
  hf.comp_homeomorph (Homeomorph.prodComm ..)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
