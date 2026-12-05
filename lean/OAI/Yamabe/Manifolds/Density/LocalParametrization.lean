module
import Mathlib.Analysis.Calculus.ContDiff.Basic
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Thickness
public import OAI.Yamabe.Manifolds.Density.Frame
public import OAI.Yamabe.Manifolds.DensityPolish

namespace OAI

/-! Charts parametrized by Euclidean space `Fin n → ℝ`. -/

@[expose] public section
noncomputable section

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace Yamabe.Manifolds

universe u v

venues.{u,v} X E (n := 1)

variable {n : ℕ}

local notation:arg "D" n:arg => Fin n → ℝ

namespace Density

/-- An open set parametrized from a Euclidean domain. -/
structure ChartParametrization (p : (D n) → X) (c : Set (D n)) (q : X → (D n)) : Prop where
  measurableSet : MeasurableSet c
  uniqueDiffOnLeaves : UniqueDiffOnLeaves c
  smoothOn : SmoothOn 1 p c
  isOpen : IsOpen (p '' c)
  leftInvOn : LeftInvOn q p c
  smoothOn_inv : SmoothOn 1 q (p '' c)

variable {p : (D n) → X} {c : Set (D n)} {q : X → (D n)}

namespace ChartParametrization

variable (h : ChartParametrization p c q)
include h

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
lemma injOn : InjOn p c := h.leftInvOn.injOn
omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
lemma uniqueDiffOnLeaves_image : UniqueDiffOnLeaves (p '' c) := uniqueDiffOnLeaves_of_isOpen h.isOpen
omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
lemma leftInvOn_image : LeftInvOn p q (p '' c) := h.leftInvOn.rightInvOn_image
omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
lemma mapsTo : MapsTo q (p '' c) c := h.leftInvOn.mapsTo Subset.rfl

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
lemma smoothAt {x : X} (hx : x ∈ p '' c) : SmoothAt 1 q x :=
  (h.smoothOn_inv x hx).smoothAt (h.isOpen.mem_nhds hx)

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
lemma diff_left {z} (hz : z ∈ c) :
    LeftInverse (diff q (p z)) (diffWithin p c z) := by
  have H := diffWithin_comp_smoothAt hz h.uniqueDiffOnLeaves (h.smoothAt (mem_image_of_mem _ hz)) (h.smoothOn z hz)
  rw [diffWithin_congr_on hz (show EqOn (q ∘ p) id c from h.leftInvOn),
    diffWithin_id hz h.uniqueDiffOnLeaves] at H
  exact fun _ => DFunLike.congr_fun H.symm _

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
lemma diff_surj {x} (hx : x ∈ p '' c) : Surjective (diff q x) := by
  rcases hx with ⟨z,hz,rfl⟩
  exact (h.diff_left hz).surjective

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
lemma diffWithin_bijective {z} (hz : z ∈ c) : Bijective (diffWithin p c z) := by
  refine ⟨(h.diff_left hz).injective, ?_⟩
  have hx := mem_image_of_mem p hz
  have H := diffWithin_comp hx h.uniqueDiffOnLeaves_image (h.smoothOn _ (h.mapsTo hx)) (h.smoothOn_inv _ hx) h.mapsTo
  rw [diffWithin_congr_on hx (show EqOn (p ∘ q) id _ from h.leftInvOn_image),
    diffWithin_id hx h.uniqueDiffOnLeaves_image,
    h.leftInvOn hz] at H
  exact fun _ => ⟨_, DFunLike.congr_fun H.symm _⟩

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
lemma preimage_eq (s : Set X) : p ⁻¹' s ∩ c = q '' (s ∩ p '' c) := by
  rw [←image_preimage_inter]
  exact (h.leftInvOn.mono inter_subset_right).image_image.symm

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
lemma uniqueDiffOnLeaves_preimage {s : Set X} (hs : UniqueDiffOnLeaves s) : UniqueDiffOnLeaves
    (p ⁻¹' s ∩ c) := by
  rw [h.preimage_eq]
  exact (hs.inter h.isOpen).image' (fun _ hx => h.smoothAt hx.2) fun _ hx => h.diff_surj hx.2

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
lemma mem_nhds {x} (hx : x ∈ p '' c) (hi : Inside x) : c ∈ 𝓝 (q x) := by
  rw [←insideWithin_selfModel]
  exact (h.smoothAt hx).insideWithin_target (hi.within (h.isOpen.mem_nhds hx)) (h.diff_surj hx)
    (eventually_mem_nhdsWithin.mono h.mapsTo)

end ChartParametrization

lemma exists_plaque (hn : Module.finrank ℝ E = n) (x : X) :
    ∃ (p : (D n) → X), ∃ c q, ChartParametrization p c q ∧ x ∈ p '' c := by
  let e := frameEquiv _ (someFrame_bijective hn)
  let p := inverseCoord x ∘ e
  let q := e.symm ∘ coord x
  have hl : LeftInvOn p q (chartSource x) := fun y hy => by
    simpa only [p, q, comp_apply, e.apply_symm_apply] using inverseCoord_coord_plain hy
  have hq : SmoothOn 1 q (chartSource x) := (Smooth.of_contDiff e.symm.contDiff).comp_smoothOn (RegularModel.smoothOn_coord x)
  have hc : q '' chartSource x = e.symm '' leafTarget x := by rw [leafTarget, leafSet_plain, inter_univ, ←image_comp]
  refine ⟨p, q '' chartSource x, q, ⟨?_, ?_, ?_, ?_, hl.rightInvOn_image, ?_⟩, ?_⟩
  · have := vol_polishSpace X
    rw [←range_domRestrict]
    exact (hq.continuousOn.measurableEmbedding (isOpen_chartSource x).measurableSet hl.injOn).measurableSet_range
  · rw [hc]
    exact uniqueDiffOnLeaves_of_uniqueDiffOn ((uniqueDiffOn_leafTarget x).image
      (fun _ _ => e.symm.hasFDerivAt.hasFDerivWithinAt) fun _ _ => e.symm.surjective.denseRange)
  · rw [hc]
    refine (smoothOn_inverseCoord x).comp (Smooth.of_contDiff e.contDiff).smoothOn ?_
    rintro _ ⟨y,hy,rfl⟩
    rwa [e.apply_symm_apply]
  · rw [hl.image_image]; exact isOpen_chartSource x
  · rwa [hl.image_image]
  · rw [hl.image_image]; exact mem_chartSource x

end Density

end Yamabe.Manifolds

end

end

end OAI
