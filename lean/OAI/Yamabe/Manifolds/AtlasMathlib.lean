module

public import OAI.Yamabe.Manifolds.AtlasConstruction
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

namespace OAI

/-!
# Comparing with mathlib manifolds

The class `CompatibleCharts I X` says the extended preferred charts are smooth both
ways. Between such spaces,

* `Smooth.contMDiff`: Manifolds smooth implies mathlib smooth, also `SmoothWithin` implies
  `ContMDiffWithinAt`.
* `Smooth.of_contMDiff`: the converse, here for boundaryless source model.
  (A pointwise converse for `SmoothAt` requires mathlib smoothness in a whole
  neighborhood if `n = ⊤`.)

Constructions for boundaryless manifolds:
* `spaceMathlib`: mathlib to Manifolds.
* `charted`: Manifolds to mathlib.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace Yamabe.Manifolds

universe u

section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

def mathPatch (x : X) : Patch X E :=
  ⟨(extChartAt I x).source, extChartAt I x, (extChartAt I x).symm⟩

theorem tgt_mathPatch (x : X) : (mathPatch I x).tgt = (extChartAt I x).target :=
  (extChartAt I x).image_source_eq_target

theorem mem_mathPatch (x : X) : x ∈ (mathPatch I x).source :=
  mem_extChartAt_source x

theorem topo_mathPatch (x : X) : (mathPatch I x).Topological where
  isOpen := isOpen_extChartAt_source x
  left _ hx := (extChartAt I x).left_inv hx
  continuous_forward := continuousOn_extChartAt x
  continuous_inverse := by rw [tgt_mathPatch]; exact continuousOn_extChartAt_symm x

/-- The Manifolds and mathlib smooth structures match: mathlib extended preferred
charts are Manifolds smooth both ways. No `IsManifold` assumption is needed to
state this or to derive comparison results. -/
class CompatibleCharts (X : Type*) [TopologicalSpace X] [Space X] [ChartedSpace H X] : Prop where
  compatible (x : X) : (mathPatch I x).Compatible ⊤

instance : CompatibleCharts 𝓘(ℝ, E) E :=
  ⟨fun _ ↦ ⟨topo_mathPatch _ _, smooth_id.smoothOn, smooth_id.smoothOn⟩⟩

variable {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  (J : ModelWithCorners ℝ F K) {Y : Type*} [TopologicalSpace Y] [ChartedSpace K Y]
  [Space X] [Space Y] [CompatibleCharts I X] [CompatibleCharts J Y]

theorem ok_mathPatch (x : X) : (mathPatch I x).Compatible ⊤ := CompatibleCharts.compatible x

theorem CompatibleCharts.smoothOn_ext (x : X) : SmoothOn ⊤ (extChartAt I x) (extChartAt I x).source :=
  (ok_mathPatch I x).smoothOn_forward

theorem CompatibleCharts.smoothOn_ext_symm (x : X) : SmoothOn ⊤ (extChartAt I x).symm
    (extChartAt I x).target := by
  rw [← tgt_mathPatch]
  exact (ok_mathPatch I x).smoothOn_inverse

instance : CompatibleCharts (I.prod J) (X × Y) := by
  refine ⟨fun x ↦ ⟨topo_mathPatch _ x, ?_, ?_⟩⟩
  · change SmoothOn ⊤ (extChartAt (I.prod J) x) (extChartAt (I.prod J) x).source
    rw [extChartAt_prod]
    exact ((CompatibleCharts.smoothOn_ext I x.1).comp smoothOn_fst (fun _ hx ↦ hx.1)).prodMk
      ((CompatibleCharts.smoothOn_ext J x.2).comp smoothOn_snd (fun _ hx ↦ hx.2))
  · rw [tgt_mathPatch]
    change SmoothOn ⊤ (extChartAt (I.prod J) x).symm _
    rw [extChartAt_prod]
    exact ((CompatibleCharts.smoothOn_ext_symm I x.1).comp smoothOn_fst (fun _ hx ↦ hx.1)).prodMk
      ((CompatibleCharts.smoothOn_ext_symm J x.2).comp smoothOn_snd (fun _ hx ↦ hx.2))

variable {n : ℕ∞} {f : X → Y} {x : X} {s : Set X}

theorem SmoothWithin.contMDiffWithinAt (h : SmoothWithin n f s x) :
    ContMDiffWithinAt I J n f s x := by
  rw [contMDiffWithinAt_iff']
  refine ⟨h.continuousWithinAt, SmoothWithin.contDiffWithinAt ?_⟩
  have he := (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hb := ((ok_mathPatch J (f x)).smoothAt (mem_mathPatch J _)).of_le (m := n) le_top
  have hi := (((CompatibleCharts.smoothOn_ext_symm I x).smoothWithin
    ((extChartAt I x).map_source (mem_extChartAt_source x))).of_le (m := n) le_top)
  exact (hb.comp_smoothWithin h).comp_of_eq (hi.mono inter_subset_left) (fun _ hz ↦ hz.2.1) he

theorem SmoothOn.contMDiffOn (h : SmoothOn n f s) : ContMDiffOn I J n f s :=
  fun x hx ↦ (h x hx).contMDiffWithinAt I J

theorem SmoothAt.contMDiffAt (h : SmoothAt n f x) : ContMDiffAt I J n f x :=
  SmoothWithin.contMDiffWithinAt I J h

theorem Smooth.contMDiff (h : Smooth n f) : ContMDiff I J n f :=
  fun x ↦ (h x).contMDiffAt I J

/-- Reverse direction assuming extendibility of the coordinate expression. -/
theorem smoothAt_of_chart (hc : ContinuousAt f x)
    (h : SmoothWithin n (extChartAt J (f x) ∘ f ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x x)) : SmoothAt n f x := by
  let p := mathPatch I x
  let q := mathPatch J (f x)
  have hp : p.Compatible ⊤ := ok_mathPatch I x
  have hq : q.Compatible ⊤ := ok_mathPatch J _
  have hx : x ∈ p.source := mem_mathPatch I x
  have hy : f x ∈ q.source := mem_mathPatch J _
  have hs : SmoothAt n (q.forward ∘ f) x := by
    have h' : SmoothAt n ((q.forward ∘ f ∘ p.inverse) ∘ p.forward) x :=
      h.comp ((hp.smoothAt hx).of_le le_top).smoothWithin (fun _ _ ↦ mem_range_self _)
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [hp.isOpen.mem_nhds hx] with z hz using congrArg (q.forward ∘ f) (hp.left hz).symm
  have hm := hc.eventually (hq.isOpen.eventually_mem hy)
  have hs' : SmoothAt n (q.inverse ∘ q.forward ∘ f) x :=
    ((hq.smoothOn_inverse.smoothWithin (q.maps_forward hy)).of_le le_top).comp'_of_eq hs.smoothWithin
      ((hm.mono (fun _ hz ↦ q.maps_forward hz)).filter_mono nhdsWithin_le_nhds) rfl
  exact hs'.congr_of_eventuallyEq (hm.mono (fun _ hz ↦ (hq.left hz).symm))

variable {I J} [I.Boundaryless]

theorem SmoothAt.of_contMDiffAt (h : ContMDiffAt I J n f x) (hn : n ≠ ⊤) : SmoothAt n f x := by
  obtain ⟨hc, h'⟩ := contMDiffAt_iff.mp h
  exact smoothAt_of_chart I J hc
    (SmoothAt.of_contDiffAt (h'.contDiffAt (by rw [I.range_eq_univ]; exact univ_mem)) hn).smoothWithin

theorem SmoothAt.of_eventually_contMDiffAt (h : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y) :
    SmoothAt n f x := by
  rw [smoothAt_iff]
  filter_upwards [h] with y hy
  rw [fits_iff_forall_nat]
  exact fun k hk ↦ (SmoothAt.of_contMDiffAt (hy.of_le (WithTop.coe_le_coe.mpr hk)) (by simp)).fits

theorem Smooth.of_contMDiff (h : ContMDiff I J n f) : Smooth n f :=
  fun _ ↦ SmoothAt.of_eventually_contMDiffAt (Eventually.of_forall h)

end

/-! ## From mathlib -/

section
variable {E : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (X : Type u) [TopologicalSpace X] [ChartedSpace H X]
  [I.Boundaryless] [IsManifold I ∞ X]

theorem based_mathPatch : BasedAtlas ⊤ (mathPatch I (X := X)) where
  mem := mem_mathPatch I
  regular x := (topo_mathPatch I _).regular_of_open (by
    rw [tgt_mathPatch]
    exact isOpen_extChartAt_target x)
  fits x y := by
    unfold Patch.Fits Patch.overlap
    rw [tgt_mathPatch, smoothOn_iff_contDiffOn]
    · exact contDiffOn_ext_coord_change y x
    · exact (continuousOn_extChartAt_symm x).isOpen_inter_preimage
        (isOpen_extChartAt_target x) (isOpen_extChartAt_source y)

@[implicit_reducible] def spaceMathlib : Space X := (based_mathPatch I X).space

@[implicit_reducible] def modelMathlib :
    letI := spaceMathlib I X; Model X E :=
  (based_mathPatch I X).model

theorem plainMathlib : letI := spaceMathlib I X; Unparameterized X :=
  (based_mathPatch I X).plain

theorem regMathlib : letI := spaceMathlib I X; letI := modelMathlib I X; RegularModel X ⊤ :=
  (based_mathPatch I X).reg

theorem fullMathlib : letI := spaceMathlib I X; letI := modelMathlib I X; Boundaryless X :=
  (based_mathPatch I X).full fun x ↦ by
    rw [tgt_mathPatch]
    exact (isOpen_extChartAt_target x).mem_nhds
      ((extChartAt I x).map_source (mem_extChartAt_source x))

theorem matchMathlib : letI := spaceMathlib I X; CompatibleCharts I X :=
  letI := spaceMathlib I X
  ⟨(based_mathPatch I X).ok⟩

end

/-! ## To mathlib -/

theorem LocalDiffeomorphismAt.exists_partialHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Space X] [Space Y] {n : ℕ∞} {f : X → Y} {x : X}
    (h : LocalDiffeomorphismAt n f x) :
    ∃ a : OpenPartialHomeomorph X Y,
      x ∈ a.source ∧ f = a ∧ SmoothOn n a a.source ∧ SmoothOn n a.symm a.target := by
  obtain ⟨a, hx, hs, rfl⟩ := h.localHomeomorphismAt.exists_subset h.eventually
  refine ⟨a, hx, rfl, fun z hz ↦ (show LocalDiffeomorphismAt _ _ _ from hs hz).smoothAt.smoothWithin, ?_⟩
  intro y hy
  obtain ⟨z, hz, rfl⟩ := a.surjOn hy
  exact ((show LocalDiffeomorphismAt _ _ _ from hs hz).of_left (a.eventually_left_inverse hz)).inv_smoothAt.smoothWithin

section
variable (X : Type*) {E F : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] (e : E ≃L[ℝ] F)

theorem charted_aux (x : X) : LocalDiffeomorphismAt ⊤ (e ∘ coord x) x :=
  (LocalDiffeomorphismAt.cle e).comp ((ok_coordPatch ⊤ _).localInverseAt (RegularModel.mem ⊤ _)
    (by rw [tgt_coordPatch]; exact Boundaryless.inside x)).localDiffeomorphismAt

/-- Mathlib charted space structure with model space `F`, after choosing
a linear isomorphism from `E` to `F`. -/
@[implicit_reducible] def charted : ChartedSpace F X where
  atlas := {a | SmoothOn ⊤ a a.source ∧ SmoothOn ⊤ a.symm a.target}
  chartAt x := (charted_aux X e x).exists_partialHomeomorph.choose
  mem_chart_source x := (charted_aux X e x).exists_partialHomeomorph.choose_spec.1
  chart_mem_atlas x := (charted_aux X e x).exists_partialHomeomorph.choose_spec.2.2

theorem charted_isManifold :
    letI := charted X e; IsManifold 𝓘(ℝ, F) ∞ X := by
  let := charted X e
  refine isManifold_of_contDiffOn _ _ _ (fun a b ha hb ↦ ?_)
  have h : SmoothOn ⊤ (b ∘ a.symm) (a.target ∩ a.symm ⁻¹' b.source) :=
    hb.1.comp_inter ha.2
  exact h.contDiffOn.mono inter_subset_left

theorem charted_chartAt (x : X) :
    letI := charted X e; ⇑(chartAt F x) = e ∘ coord x :=
  (charted_aux X e x).exists_partialHomeomorph.choose_spec.2.1.symm

theorem charted_match : letI := charted X e; CompatibleCharts 𝓘(ℝ, F) X := by
  let := charted X e
  refine ⟨fun x ↦ ?_⟩
  have ha := chart_mem_atlas F x
  refine ⟨topo_mathPatch _ x, ha.1.mono (fun _ hz ↦ hz.1), ?_⟩
  rw [tgt_mathPatch]
  exact ha.2.mono (fun _ hz ↦ hz.2)

end
end Yamabe.Manifolds

end

end

end OAI
