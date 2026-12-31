module

public import OAI.NumberTheory.Langlands.UFrame.Spot
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Compactification.StoneCech

/-!
# Spot topology and reindexing
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.UFrame

open MeasureTheory Filter
open scoped Topology NNReal

variable {I : Type*} {U : UFrame I}
variable {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}

namespace Tame

section Ops
variable {E : Type*} [TopologicalSpace E] {f g : ∀ i, Ω i → E}

theorem congr (hf : U.Tame μ f) (h : ∀ᶠ i in U.f, f i =ᵐ[μ i] g i) :
    U.Tame μ g where
  compact := by
    obtain ⟨K, hK, hk⟩ := hf.compact
    refine ⟨K, hK, ?_⟩
    filter_upwards [hk, h] with i hi he
    filter_upwards [hi, he] with x hx hfg
    rwa [← hfg]
  meas := by
    filter_upwards [hf.meas, h] with _ hi he using hi.congr he

theorem const (x : E) : U.Tame μ (fun _ _ => x) where
  compact := ⟨{x}, isCompact_singleton, by simp⟩
  meas := Eventually.of_forall fun _ => aestronglyMeasurable_const

variable {F : Type*} [TopologicalSpace F] {y : ∀ i, Ω i → F}

theorem comp (hf : U.Tame μ f) {r : E → F} (hr : Continuous r) :
    U.Tame μ (fun i x => r (f i x)) where
  compact := by
    obtain ⟨K, hK, hk⟩ := hf.compact
    exact ⟨r '' K, hK.image hr, hk.mono fun _ hi => hi.mono fun _ hx => ⟨_, hx, rfl⟩⟩
  meas := hf.meas.mono fun _ hi => hr.comp_aestronglyMeasurable hi

theorem prodMk (hf : U.Tame μ f) (hy : U.Tame μ y) :
    U.Tame μ (fun i x => (f i x, y i x)) where
  compact := by
    obtain ⟨K, hK, hk⟩ := hf.compact
    obtain ⟨L, hL, hl⟩ := hy.compact
    refine ⟨K ×ˢ L, hK.prod hL, ?_⟩
    filter_upwards [hk, hl] with _ hi hj using hi.and hj
  meas := by
    filter_upwards [hf.meas, hy.meas] with _ hi hj using hi.prodMk hj

theorem comp₂ (hf : U.Tame μ f) (hy : U.Tame μ y) {G : Type*} [TopologicalSpace G]
    {r : E → F → G} (hr : Continuous fun z : E × F => r z.1 z.2) :
    U.Tame μ (fun i x => r (f i x) (y i x)) :=
  (hf.prodMk hy).comp hr

theorem add [Add E] [ContinuousAdd E] (hf : U.Tame μ f) (hg : U.Tame μ g) :
    U.Tame μ (fun i x => f i x + g i x) :=
  hf.comp₂ hg continuous_add

theorem sub [Sub E] [ContinuousSub E] (hf : U.Tame μ f) (hg : U.Tame μ g) :
    U.Tame μ (fun i x => f i x - g i x) :=
  hf.comp₂ hg continuous_sub

theorem mul [Mul E] [ContinuousMul E] (hf : U.Tame μ f) (hg : U.Tame μ g) :
    U.Tame μ (fun i x => f i x * g i x) :=
  hf.comp₂ hg continuous_mul

theorem smul [SMul E F] [ContinuousSMul E F] (hf : U.Tame μ f) (hy : U.Tame μ y) :
    U.Tame μ (fun i x => f i x • y i x) :=
  hf.comp₂ hy continuous_smul

theorem neg [Neg E] [ContinuousNeg E] (hf : U.Tame μ f) :
    U.Tame μ (fun i x => -f i x) :=
  hf.comp continuous_neg

theorem sum [AddCommMonoid E] [ContinuousAdd E] {ι : Type*}
    {x : ι → ∀ i, Ω i → E} (s : Finset ι) (h : ∀ j ∈ s, U.Tame μ (x j)) :
    U.Tame μ (fun i y => ∑ j ∈ s, x j i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (U := U) (μ := μ) (0 : E)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem indicator [Zero E] (hf : U.Tame μ f) {s : ∀ i, Set (Ω i)}
    (hs : ∀ᶠ i in U.f, MeasurableSet (s i)) : U.Tame μ (fun i => (s i).indicator (f i)) where
  compact := by
    obtain ⟨K, hK, hk⟩ := hf.compact
    refine ⟨insert 0 K, hK.insert _, hk.mono fun i hi => hi.mono fun x hx => ?_⟩
    by_cases h : x ∈ s i
    · rw [Set.indicator_of_mem h]; exact Set.mem_insert_of_mem _ hx
    · rw [Set.indicator_of_notMem h]; simp
  meas := by
    filter_upwards [hf.meas, hs] with _ hi hj using hi.indicator hj

theorem pull (hf : U.Tame μ f) {Ω' : I → Type*} [∀ i, MeasurableSpace (Ω' i)]
    {ν : ∀ i, Measure (Ω' i)} {r : ∀ i, Ω' i → Ω i}
    (h : ∀ᶠ i in U.f, Measure.QuasiMeasurePreserving (r i) (ν i) (μ i)) :
    U.Tame ν (fun i x => f i (r i x)) where
  compact := by
    obtain ⟨K, hK, hk⟩ := hf.compact
    refine ⟨K, hK, ?_⟩
    filter_upwards [hk, h] with _ hi hj using hj.ae hi
  meas := by
    filter_upwards [hf.meas, h] with _ hi hj using hi.comp_quasiMeasurePreserving hj

end Ops

theorem pi {ι : Type*} [Finite ι] {E : ι → Type*} [∀ j, TopologicalSpace (E j)] [∀ j, Nonempty (E j)]
    (f : ∀ i, Ω i → ∀ j, E j)
    (hf : ∀ j, U.Tame μ (fun i x => f i x j)) : U.Tame μ f := by
  classical
  let := Fintype.ofFinite ι
  have (s : Finset ι) : ∃ g : ∀ i, Ω i → ∀ j, E j,
      U.Tame μ g ∧ ∀ i x, ∀ j ∈ s, g i x j = f i x j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, const (Classical.ofNonempty), by simp⟩
    | @insert j s hj ih =>
      obtain ⟨g, hg, he⟩ := ih
      refine ⟨_, (hg.prodMk (hf j)).comp (continuous_update j), ?_⟩
      intro i x l hl
      rcases Finset.mem_insert.mp hl with rfl | h
      · exact Function.update_self ..
      · rw [Function.update_of_ne (show l ≠ j from fun e => hj (e ▸ h))]
        exact he i x l h
  obtain ⟨g, hg, he⟩ := this Finset.univ
  simpa [show g = f by funext; exact he _ _ _ (by simp)] using hg

variable {E : Type*} [SeminormedAddGroup E] {f : ∀ i, Ω i → E}

theorem of_bound [ProperSpace E] (hf : ∀ᶠ i in U.f, AEStronglyMeasurable (f i) (μ i))
    (C : ℝ) (hb : ∀ᶠ i in U.f, ∀ᵐ x ∂μ i, ‖f i x‖ ≤ C) : U.Tame μ f :=
  ⟨⟨_, isCompact_closedBall 0 C, by simpa using hb⟩, hf⟩

theorem norm (hf : U.Tame μ f) : U.Tame μ (fun i x => ‖f i x‖) :=
  hf.comp continuous_norm

theorem bound (hf : U.Tame μ f) : ∃ C : ℝ, ∀ᶠ i in U.f, ∀ᵐ x ∂μ i, ‖f i x‖ ≤ C := by
  obtain ⟨_, hK, hk⟩ := hf.compact
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  exact ⟨C, hk.mono fun _ hi => hi.mono fun _ hx => hC _ hx⟩

end Tame

namespace Spot

instance : TopologicalSpace (U.Spot μ) := by
  unfold Spot
  infer_instance

theorem continuous_coe : Continuous (fun w : U.Spot μ => w.1) := continuous_subtype_val

theorem isOpen_eventually (P : Sigma Ω → Prop) :
    IsOpen {w : U.Spot μ | ∀ᶠ z in w.f, P z} :=
  (ultrafilter_isOpen_basic {z | P z}).preimage continuous_coe

instance : CompactSpace (U.Spot μ) := by
  change CompactSpace ↥{v : Ultrafilter (Sigma Ω) | (v : Filter _) ≤ U.tail μ}
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  have he : {v : Ultrafilter (Sigma Ω) | (v : Filter _) ≤ U.tail μ} =
      ⋂ s ∈ U.tail μ, {v | s ∈ v} := by
    ext
    simp only [Set.mem_ofPred, Set.mem_iInter]
    rfl
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => ultrafilter_isClosed_basic _

end Spot

theorem Tame.continuous {E : Type*} [TopologicalSpace E] [T3Space E] [Nonempty E]
    {g : ∀ i, Ω i → E} (hg : U.Tame μ g) :
    Continuous (fun w : U.Spot μ => w.eval g) := by
  rw [continuous_iff_continuousAt]
  intro w s hs
  obtain ⟨t, ht, hc, hts⟩ := exists_mem_nhds_isClosed_subset hs
  apply mem_of_superset
    ((Spot.isOpen_eventually (fun z : Sigma Ω => g z.1 z.2 ∈ t)).mem_nhds
      (show ∀ᶠ z in w.f, _ from hg.tendsto w ht))
  intro v hv
  exact hts (hc.mem_of_tendsto (hg.tendsto v) hv)

variable {Ω' : I → Type*} [∀ i, MeasurableSpace (Ω' i)]

/-- Slides from phase space μ to ν, allowing reindexing at both AE and Spot levels. -/
structure Slide (U : UFrame I) (μ : ∀ i, Measure (Ω i)) (ν : ∀ i, Measure (Ω' i))
    (r : ∀ i, Ω i → Ω' i) : Prop where
  qmp : ∀ᶠ i in U.f, Measure.QuasiMeasurePreserving (r i) (μ i) (ν i)
  tail : Tendsto (fun z : Sigma Ω => (⟨z.1, r z.1 z.2⟩ : Sigma Ω')) (U.tail μ) (U.tail ν)

variable {ν : ∀ i, Measure (Ω' i)} {r : ∀ i, Ω i → Ω' i}

def Slide.spot (hr : U.Slide μ ν r) (w : U.Spot μ) : U.Spot ν :=
  ⟨w.1.map (fun z : Sigma Ω => (⟨z.1, r z.1 z.2⟩ : Sigma Ω')),
    hr.tail.mono_left w.le_tail⟩

theorem Slide.eval (hr : U.Slide μ ν r) (w : U.Spot μ)
    {E : Type*} [TopologicalSpace E] [Nonempty E] (g : ∀ i, Ω' i → E) :
    w.eval (fun i x => g i (r i x)) = (hr.spot w).eval g := by
  simp only [Spot.eval, limUnder, Spot.f, Slide.spot, UFrame.f,
    Ultrafilter.coe_map, map_map, Function.comp_def]

theorem Tame.slide {E : Type*} [TopologicalSpace E] {g : ∀ i, Ω' i → E} (hg : U.Tame ν g)
    (hr : U.Slide μ ν r) : U.Tame μ (fun i x => g i (r i x)) :=
  hg.pull hr.qmp

open scoped ENNReal

theorem Slide.of_map_le (C : ℝ≥0) (h : ∀ᶠ i in U.f, Measurable (r i) ∧
    Measure.map (r i) (μ i) ≤ (C : ℝ≥0∞) • ν i) : U.Slide μ ν r where
  qmp := by
    filter_upwards [h] with i hi
    refine ⟨hi.1, fun s hs => le_zero_iff.mp (le_trans (hi.2 s) ?_)⟩
    simp [hs]
  tail := by
    intro s hs
    let t (i : I) : Set (Ω' i) := {x | (⟨i, x⟩ : Sigma Ω') ∉ s}
    have hs' : Tendsto (fun i => ν i (t i)) U.f (𝓝 0) := hs
    have hd := ENNReal.Tendsto.const_mul hs' (Or.inr (ENNReal.coe_ne_top (r := C)))
    rw [mul_zero] at hd
    show Tendsto (fun i => μ i (r i ⁻¹' t i)) U.f (𝓝 0)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    · exact Eventually.of_forall fun _ => zero_le
    · filter_upwards [h] with i hi
      exact (Measure.le_map_apply hi.1.aemeasurable _).trans (hi.2 _)

end OAI.NumberTheory.Langlands.UFrame
