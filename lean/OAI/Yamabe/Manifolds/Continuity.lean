module
public import OAI.Yamabe.Manifolds.Model
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Manifolds.Dugundji

namespace OAI

/-!
# C^0 and continuity

On plain manifolds, smoothness at order zero is just continuity, provided we
work on locally closed sets on a locally compact source manifold. More
generally it suffices that chart images are locally closed, as is the case
on full (boundaryless) manifolds without local compactness.

The point is that `SmoothWithin`, even in order zero, imposes extendibility of local
representatives past set and manifold boundaries. We get this from the
Dugundji extension theorem.

* `smooth_zero_iff`, `smoothOn_zero_iff`, `smoothAt_zero_iff`, `smoothWithin_zero_iff`.
* With suffix `_full` for full source manifold instead of locally compact.

Hypothesis `RegularModel _ 0` must be inferred at application. The downward-closure
instances live in other files.
-/

public section
open Set Filter Topology

namespace Yamabe.Manifolds

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Unparameterized X] [RegularModel X 0]
variable {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Unparameterized Y] [RegularModel Y 0]

include E

namespace ZerothOrder

/-- In a plain manifold `inverseCoord` undoes `coord` on the chart. -/
private theorem undo (x : X) : LeftInvOn (inverseCoord x) (coord x) (chartSource x) := by
  intro y hy
  unfold inverseCoord
  rw [show Space.parameter x = Space.parameter y from Unparameterized.leaf _ _]
  exact RegularModel.leftInv (n := 0) x hy

private theorem smoothOn_inv (x : X) :
    SmoothOn 0 (inverseCoord x) (coord x '' chartSource x) := by
  let f (e : E) : Param (Space.parameters X) × E := (Space.parameter x, e)
  have hs : SmoothOn 0 f (coord x '' chartSource x) := smoothOn_const.prodMk smoothOn_id
  have hm : MapsTo f (coord x '' chartSource x) (chartImage x) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,hy, Prod.ext (Unparameterized.leaf _ _) rfl⟩
  exact (RegularModel.smoothOn_chartInverse x).comp hs hm

omit [Unparameterized X] in
private theorem chartSource_nhds (x : X) : chartSource x ∈ 𝓝 x :=
  (RegularModel.isOpen (n := 0) x).mem_nhds (RegularModel.mem (n := 0) x)

/-- Arbitrarily small neighborhoods with closed coordinate image. -/
private def ClosedChartBasis (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ w ∈ 𝓝 x, w ⊆ U ∩ chartSource x ∧ IsClosed (coord x '' w)

omit [Unparameterized X] in
private theorem closedChartBasis_of_locallyCompact [LocallyCompactSpace X] (x : X) :
    ClosedChartBasis x := by
  intro U hU
  obtain ⟨w,hw,hsub,hc⟩ := LocallyCompactSpace.local_compact_nhds x _ (inter_mem hU (chartSource_nhds x))
  refine ⟨w, hw, hsub, IsCompact.isClosed (hc.image_of_continuousOn ?_)⟩
  exact (RegularModel.smoothOn_coord (n := 0) x).continuousOn.mono (hsub.trans inter_subset_right)

private theorem closedChartBasis_full [Boundaryless X] (x : X) : ClosedChartBasis x := by
  intro U hU
  have hx := RegularModel.mem (n := 0) x
  have hn : coord x '' chartSource x ∈ 𝓝 (coord x x) :=
    mem_of_superset (Boundaryless.inside x) (image_mono inter_subset_left)
  have hc : ContinuousAt (inverseCoord x) (coord x x) :=
    ((smoothOn_inv x).continuousOn _ ⟨x,hx,rfl⟩).continuousAt hn
  have hp : inverseCoord x ⁻¹' U ∈ 𝓝 (coord x x) :=
    hc.preimage_mem_nhds (by rwa [undo x hx])
  obtain ⟨K,hK,hcl,hsub⟩ := exists_mem_nhds_isClosed_subset (inter_mem hp hn)
  let w := (U ∩ chartSource x) ∩ (coord x ⁻¹' K)
  have hc' : ContinuousAt (coord x) x :=
    ((RegularModel.smoothOn_coord (n := 0) x).continuousOn x hx).continuousAt (chartSource_nhds x)
  refine ⟨w, inter_mem (inter_mem hU (chartSource_nhds x)) (hc'.preimage_mem_nhds hK),
    inter_subset_left, ?_⟩
  have heq : coord x '' w = K := by
    refine le_antisymm (by rintro _ ⟨y,hy,rfl⟩; exact hy.2) ?_
    intro z hz
    rcases hsub hz with ⟨hu,y,hy,rfl⟩
    rw [mem_preimage, undo x hy] at hu
    exact ⟨y,⟨⟨hu,hy⟩,hz⟩,rfl⟩
  rwa [heq]

private theorem ClosedChartBasis.shrink {x : X} (h : ClosedChartBasis x) {s : Set X} (hx : x ∈ s)
    (hs : IsLocallyClosed s) {U : Set X} (hU : U ∈ 𝓝[s] x) :
    ∃ w ∈ 𝓝[s] x, w ⊆ s ∧ w ⊆ U ∧ w ⊆ chartSource x ∧ IsClosed (coord x '' w) := by
  obtain ⟨o,c,ho,hc,rfl⟩ := hs
  obtain ⟨V,hV,hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
  obtain ⟨w,hw,hwsub,hwcl⟩ := h _ (inter_mem hV (ho.mem_nhds hx.1))
  have hwc : w ⊆ chartSource x := hwsub.trans inter_subset_right
  have hw' : w ∩ c ⊆ o ∩ c := fun y hy => ⟨(hwsub hy.1).1.2, hy.2⟩
  refine ⟨w ∩ c, inter_mem (mem_nhdsWithin_of_mem_nhds hw)
    (mem_of_superset self_mem_nhdsWithin inter_subset_right),
    hw', (fun y hy => hVU ⟨(hwsub hy.1).1.1, hw' hy⟩),
    inter_subset_left.trans hwc, ?_⟩
  have hc' : ContinuousOn (inverseCoord x) (coord x '' w) :=
    (smoothOn_inv x).continuousOn.mono (image_mono hwc)
  have heq : coord x '' (w ∩ c) = (coord x '' w) ∩ (inverseCoord x ⁻¹' c) := by
    ext z; constructor
    · rintro ⟨y,⟨hy,hyc⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩, by rwa [mem_preimage, undo x (hwc hy)]⟩
    · rintro ⟨⟨y,hy,rfl⟩,hyc⟩
      rw [mem_preimage, undo x (hwc hy)] at hyc
      exact ⟨y,⟨hy,hyc⟩,rfl⟩
  rw [heq]
  exact hc'.preimage_isClosed_of_isClosed hwcl hc

include F
variable {f : X → Y} {s : Set X} {x : X}

private theorem smoothOn_of_window (x : X) (y : Y) (hs : s ⊆ chartSource x)
    (hcl : IsClosed (coord x '' s)) (hm : MapsTo f s (chartSource y))
    (hf : ContinuousOn f s) : SmoothOn 0 f s := by
  let f' := coord y ∘ f
  let g := f' ∘ inverseCoord x
  have hc : ContinuousOn g (coord x '' s) := by
    have hc' : ContinuousOn f' s := (RegularModel.smoothOn_coord (n := 0) y).continuousOn.comp hf hm
    apply hc'.comp ((smoothOn_inv x).continuousOn.mono (image_mono hs))
    rintro _ ⟨z,hz,rfl⟩
    rwa [undo x (hs hz)]
  obtain ⟨g',hcg,hgg⟩ := dugundji hcl hc
  have hg : Smooth 0 g' := Smooth.of_contDiff (by simpa using hcg)
  have hf' : SmoothOn 0 f' s := by
    have : SmoothOn 0 (g' ∘ coord x) s := hg.comp_smoothOn ((RegularModel.smoothOn_coord x).mono hs)
    apply this.congr
    intro z hz
    rw [Function.comp_apply, hgg (mem_image_of_mem _ hz)]
    exact (congrArg f' (undo x (hs hz))).symm
  have hm' : MapsTo f' s (coord y '' chartSource y) := fun z hz => ⟨_,hm hz,rfl⟩
  refine ((smoothOn_inv y).comp hf' hm').congr ?_
  exact fun z hz => (undo y (hm hz)).symm

private theorem smoothWithin_iff_mem (h : ClosedChartBasis x) (hx : x ∈ s) (hs : IsLocallyClosed s) :
    SmoothWithin 0 f s x ↔ ∀ᶠ z in 𝓝[s] x, ContinuousWithinAt f s z := by
  constructor
  · intro hf
    exact hf.eventually.mono fun _ hz => hz.continuousWithinAt
  intro hf
  have hc := hf.self_of_nhdsWithin hx
  obtain ⟨w,hw,hsub,hU,hwc,hcl⟩ := h.shrink hx hs
    (hf.and (hc.preimage_mem_nhdsWithin (chartSource_nhds (f x))))
  have hwf : SmoothOn 0 f w := smoothOn_of_window x (f x) hwc hcl (fun z hz => (hU hz).2)
    (fun z hz => (hU hz).1.mono hsub)
  exact (hwf x (mem_of_mem_nhdsWithin hx hw)).mono_of_mem_nhdsWithin hw

private theorem smoothWithin_iff (h : ClosedChartBasis x) (hs : IsLocallyClosed (insert x s)) :
    SmoothWithin 0 f s x ↔ ∀ᶠ z in 𝓝[insert x s] x, ContinuousWithinAt f (insert x s) z := by
  rw [← smoothWithin_iff_mem h (mem_insert _ _) hs]
  exact smoothWithin_insert.symm

private theorem smoothAt_iff (h : ClosedChartBasis x) :
    SmoothAt 0 f x ↔ ∀ᶠ z in 𝓝 x, ContinuousAt f z := by
  simpa only [smoothWithin_univ, nhdsWithin_univ, continuousWithinAt_univ] using
    (smoothWithin_iff_mem (f := f) h (mem_univ _) isOpen_univ.isLocallyClosed)

private theorem smoothOn_iff (h : ∀ x : X, ClosedChartBasis x) (hs : IsLocallyClosed s) :
    SmoothOn 0 f s ↔ ContinuousOn f s := by
  refine ⟨SmoothOn.continuousOn, fun hf x hx => (smoothWithin_iff_mem (h x) hx hs).mpr ?_⟩
  exact eventually_mem_nhdsWithin.mono fun z hz => hf z hz

private theorem smooth_iff (h : ∀ x : X, ClosedChartBasis x) :
    Smooth 0 f ↔ Continuous f := by
  refine ⟨Smooth.continuous, fun hf x => (smoothAt_iff (h x)).mpr ?_⟩
  exact .of_forall fun _ => hf.continuousAt

end ZerothOrder

include F
variable {f : X → Y} {s : Set X} {x : X}

section
variable [LocallyCompactSpace X]

theorem smoothWithin_zero_iff (hs : IsLocallyClosed (insert x s)) :
    SmoothWithin 0 f s x ↔ ∀ᶠ z in 𝓝[insert x s] x, ContinuousWithinAt f (insert x s) z :=
  ZerothOrder.smoothWithin_iff (ZerothOrder.closedChartBasis_of_locallyCompact _) hs

theorem smoothAt_zero_iff :
    SmoothAt 0 f x ↔ ∀ᶠ z in 𝓝 x, ContinuousAt f z :=
  ZerothOrder.smoothAt_iff (ZerothOrder.closedChartBasis_of_locallyCompact _)

theorem smoothOn_zero_iff (hs : IsLocallyClosed s) :
    SmoothOn 0 f s ↔ ContinuousOn f s :=
  ZerothOrder.smoothOn_iff ZerothOrder.closedChartBasis_of_locallyCompact hs

theorem smooth_zero_iff :
    Smooth 0 f ↔ Continuous f :=
  ZerothOrder.smooth_iff ZerothOrder.closedChartBasis_of_locallyCompact

end

section
variable [Boundaryless X]

theorem smoothWithin_zero_iff_full (hs : IsLocallyClosed (insert x s)) :
    SmoothWithin 0 f s x ↔ ∀ᶠ z in 𝓝[insert x s] x, ContinuousWithinAt f (insert x s) z :=
  ZerothOrder.smoothWithin_iff (ZerothOrder.closedChartBasis_full _) hs

theorem smoothAt_zero_iff_full :
    SmoothAt 0 f x ↔ ∀ᶠ z in 𝓝 x, ContinuousAt f z :=
  ZerothOrder.smoothAt_iff (ZerothOrder.closedChartBasis_full _)

theorem smoothOn_zero_iff_full (hs : IsLocallyClosed s) :
    SmoothOn 0 f s ↔ ContinuousOn f s :=
  ZerothOrder.smoothOn_iff ZerothOrder.closedChartBasis_full hs

theorem smooth_zero_iff_full :
    Smooth 0 f ↔ Continuous f :=
  ZerothOrder.smooth_iff ZerothOrder.closedChartBasis_full

end

end Yamabe.Manifolds

end

end OAI
