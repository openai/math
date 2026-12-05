module
public import OAI.Yamabe.Manifolds.ProductModel
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

namespace OAI

/-!
# Transport of thickness and interior

Push forward the `UniqueDiffOnLeaves` property of sets along maps with pointwise surjective
differential. Likewise, at (leafwise) interior points, the image point
is interior in the target set (assuming complete models).
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Yamabe.Manifolds

-- General section variables. Retained instance arguments are often helpful for inference.
variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Z G : Type*} [TopologicalSpace Z] [Space Z] [Model Z G]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m n : ℕ∞} {x y : X} {s : Set X}

/-- Interior as a point in s, leafwise. -/
def InsideWithin (s : Set X) (x : X) : Prop := leafTargetOn x s ∈ 𝓝 (coord x x)

/-- Boundaryless chart image restricted to s. -/
def chartImageOn (x : X) (s : Set X) : Set (Param (Space.parameters X) × E) :=
  fullChart x '' (chartSource x ∩ s)

variable {f : X → Y} {t : Set Y}

/-! ## Thickness -/

section
omit [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma leafSet_eq_of_mem (hy : y ∈ leafSet x) : leafSet y = leafSet x := by
  change Space.parameter y = Space.parameter x at hy
  unfold leafSet; rw [hy]

end

lemma UniqueDiffOnLeaves.inter_leafSet (hs : UniqueDiffOnLeaves s) (x : X) : UniqueDiffOnLeaves
    (s ∩ leafSet x) := by
  rintro y ⟨hy,h⟩
  have : leafTargetOn y (s ∩ leafSet x) = leafTargetOn y s := by
    rw [leafTargetOn, leafTargetOn, ← inter_assoc, inter_eq_left.mpr]
    exact fun _ hz => Eq.trans hz.1.2 h
  rw [UniqueDiffWithinLeaf, this]
  exact hs y hy

section
variable [RegularModel X 1] [RegularModel Y 1]

lemma SmoothWithin.uniqueDiffWithinLeaf_target_of_denseRange (hf : SmoothWithin 1 f s x)
    (hx : UniqueDiffWithinLeaf s x)
    (hd : DenseRange (diffWithin f s x)) (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t) :
    UniqueDiffWithinLeaf t (f x) := by
  let g := coord (f x) ∘ f ∘ inverseCoord x
  let a := coord x x
  let u := leafTargetOn x s
  let v := leafTargetOn (f x) t
  have h : g ⁻¹' v ∈ 𝓝[u] a :=
    (hf.eventually_inChart hm).mono fun _ hy => hy.1
  have h' : UniqueDiffWithinAt ℝ (g ⁻¹' v ∩ u) a :=
    (uniqueDiffWithinAt_congr (nhdsWithin_inter_of_mem h)).mpr hx
  have h'' : UniqueDiffWithinAt ℝ v (g a) :=
    ((hf.hasFDerivWithinAt_inChart.mono inter_subset_right).uniqueDiffWithinAt h' hd).mono
      (image_subset_iff.mpr inter_subset_left)
  simpa only [UniqueDiffWithinLeaf, g, a, Function.comp_apply, inverseCoord_coord_self] using h''

lemma SmoothWithin.uniqueDiffWithinLeaf_target (hf : SmoothWithin 1 f s x)
    (hx : UniqueDiffWithinLeaf s x)
    (hd : Function.Surjective (diffWithin f s x)) (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t) :
    UniqueDiffWithinLeaf t (f x) :=
  hf.uniqueDiffWithinLeaf_target_of_denseRange hx hd.denseRange hm

lemma SmoothAt.uniqueDiffWithinLeaf_target (hf : SmoothAt 1 f x) (hx : UniqueDiffWithinLeaf s x)
    (hd : Function.Surjective (diff f x)) (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t) :
    UniqueDiffWithinLeaf t (f x) := by
  refine hf.smoothWithin.uniqueDiffWithinLeaf_target hx ?_ hm
  rwa [diffWithin_mono_uniqueDiffWithinLeaf hx hf univ_mem]

lemma UniqueDiffOnLeaves.image (hs : UniqueDiffOnLeaves s) (hf : SmoothOn 1 f s)
    (hd : ∀ x ∈ s, Function.Surjective (diffWithin f s x)) : UniqueDiffOnLeaves (f '' s) := by
  rintro _ ⟨x,hx,rfl⟩
  exact (hf x hx).uniqueDiffWithinLeaf_target (hs.uniqueDiffWithinLeaf hx) (hd x hx)
    (eventually_mem_nhdsWithin.mono fun _ h => mem_image_of_mem _ h)

lemma UniqueDiffOnLeaves.image' (hs : UniqueDiffOnLeaves s) (hf : ∀ x ∈ s, SmoothAt 1 f x)
    (hd : ∀ x ∈ s, Function.Surjective (diff f x)) : UniqueDiffOnLeaves (f '' s) := by
  rintro _ ⟨x,hx,rfl⟩
  exact (hf x hx).uniqueDiffWithinLeaf_target (hs.uniqueDiffWithinLeaf hx) (hd x hx)
    (eventually_mem_nhdsWithin.mono fun _ h => mem_image_of_mem _ h)

lemma UniqueDiffOnLeaves.image_coord (hs : UniqueDiffOnLeaves s) (h : s ⊆ chartSource x) :
    UniqueDiffOnLeaves (coord x '' s) :=
  hs.image' (fun _ hy => smoothAt_coord (h hy)) fun _ hy => (coordDiff x (h hy)).surjective

lemma UniqueDiffOnLeaves.uniqueDiffOn_leafTargetOn (hs : UniqueDiffOnLeaves s) (x : X) :
    UniqueDiffOn ℝ (leafTargetOn x s) := by
  rw [leafTargetOn, inter_assoc, inter_comm _ s]
  exact (((hs.inter_leafSet x).inter_left (isOpen_chartSource x)).image_coord inter_subset_left).uniqueDiffOn

lemma UniqueDiffOnLeaves.chartImageOn (hs : UniqueDiffOnLeaves s) (x : X) : UniqueDiffOnLeaves
    (chartImageOn x s) :=
  (hs.inter_left (isOpen_chartSource _)).image' (fun _ hy => smoothAt_fullChart hy.1)
    fun _ hy => (coordDiff x hy.1).surjective

end

/-! ## Interior basics -/

section
omit [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma insideWithin_univ : InsideWithin univ x ↔ Inside x := by
  rw [InsideWithin, leafTargetOn_univ, Inside]

lemma InsideWithin.mono (hs : InsideWithin s x) {t} (h : s ⊆ t) : InsideWithin t x :=
  mem_of_superset hs (leafTargetOn_mono _ h)

lemma InsideWithin.inside (hs : InsideWithin s x) : Inside x :=
  insideWithin_univ.mp (hs.mono (subset_univ _))

lemma insideWithin_prod {p : X × Y} :
    InsideWithin (s ×ˢ t) p ↔ InsideWithin s p.1 ∧ InsideWithin t p.2 := by
  rw [InsideWithin, leafTargetOn_prod]
  exact prod_mem_nhds_iff

lemma insideWithin_param {P : Type*} [TopologicalSpace P] {p : Param P × X} {s} :
    InsideWithin s p ↔ InsideWithin (Prod.mk p.1 ⁻¹' s) p.2 := by
  rw [InsideWithin, leafTargetOn_param]; rfl

end

lemma insideWithin_selfModel {s : Set E} {z : E} :
    InsideWithin s z ↔ s ∈ 𝓝 z := by rw [InsideWithin, leafTargetOn_selfModel]; rfl

lemma InsideWithin.uniqueDiffWithinLeaf (hs : InsideWithin s x) : UniqueDiffWithinLeaf s x :=
  uniqueDiffWithinLeaf_selfModel.mp (uniqueDiffWithinLeaf_of_mem hs)

section
variable [RegularModel X 0]

lemma InsideWithin.mono_of_mem (hs : InsideWithin s x) {t} (h : t ∈ 𝓝[s] x) :
    InsideWithin t x := by
  have := leafTargetOn_mem h
  rwa [nhdsWithin_eq_nhds.mpr hs] at this

lemma InsideWithin.leaf_nhds (hs : InsideWithin s x) : s ∈ 𝓝[leafSet x] x := by
  have h : ∀ᶠ y in 𝓝 x, coord x y ∈ leafTargetOn x s :=
    (continuousAt_coord (mem_chartSource _)).eventually hs
  rw [mem_nhdsWithin_iff_eventually]
  filter_upwards [h, chartSource_mem x] with y hy hc hl
  simpa only [inverseCoord_coord hc hl] using mapsTo_invcoordOn x s hy

lemma InsideWithin.mem (hs : InsideWithin s x) : x ∈ s :=
  mem_of_mem_nhdsWithin (by rfl) hs.leaf_nhds

lemma insideWithin_iff : InsideWithin s x ↔ Inside x ∧ s ∈ 𝓝[leafSet x] x := by
  refine ⟨fun h => ⟨h.inside, h.leaf_nhds⟩, fun ⟨hx,hs⟩ => ?_⟩
  have h : InsideWithin (leafSet x) x := by
    rw [InsideWithin, leafTargetOn, inter_assoc, inter_self]
    exact hx
  exact h.mono_of_mem hs

lemma insideWithin_iff_plain [Unparameterized X] : InsideWithin s x ↔ Inside x ∧ s ∈ 𝓝 x := by
  rw [insideWithin_iff, leafSet_plain, nhdsWithin_univ]

lemma Inside.within (hx : Inside x) (hs : s ∈ 𝓝 x) : InsideWithin s x :=
  insideWithin_iff.mpr ⟨hx, mem_nhdsWithin_of_mem_nhds hs⟩

end

lemma Inside.smoothAt_inverseCoord [RegularModel X n] (hx : Inside x) : SmoothAt n
    (inverseCoord x) (coord x x) :=
  (smoothWithin_inverseCoord x).smoothAt hx

/-! ## Transport of interior -/

section
variable [RegularModel X 1] [RegularModel Y 1] [CompleteSpace E] [CompleteSpace F]

lemma SmoothWithin.insideWithin_target (hf : SmoothWithin 1 f s x) (hx : InsideWithin s x)
    (hd : Function.Surjective (diffWithin f s x))
    (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t) : InsideWithin t (f x) := by
  have h := (hf.inChart.smoothAt hx).contDiffAt.hasStrictFDerivAt'
    (hf.hasFDerivWithinAt_inChart.hasFDerivAt hx) (by simp)
  have he := h.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hd)
  simp only [Function.comp_apply, inverseCoord_coord_self] at he
  rw [InsideWithin, ← he, ← nhdsWithin_eq_nhds.mpr hx]
  exact (hf.eventually_inChart hm).mono fun _ h => h.1

lemma SmoothAt.insideWithin_target (hf : SmoothAt 1 f x) (hx : InsideWithin s x)
    (hd : Function.Surjective (diff f x))
    (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t) : InsideWithin t (f x) := by
  refine hf.smoothWithin.insideWithin_target hx ?_ hm
  rwa [diffWithin_mono_uniqueDiffWithinLeaf hx.uniqueDiffWithinLeaf hf univ_mem]

lemma SmoothAt.inside (hf : SmoothAt 1 f x) (hx : Inside x)
    (hd : Function.Surjective (diff f x)) : Inside (f x) :=
  (hf.insideWithin_target (insideWithin_univ.mpr hx) hd
    (.of_forall fun _ => mem_univ _)).inside

lemma SmoothAt.nhds_eq [Unparameterized Y] (hf : SmoothAt 1 f x) (hx : Inside x)
    (hd : Function.Surjective (diff f x)) : map f (𝓝 x) = 𝓝 (f x) := by
  apply le_antisymm hf.continuousAt
  intro t ht
  exact (insideWithin_iff_plain.mp (hf.insideWithin_target
    (insideWithin_univ.mpr hx) hd (by rw [nhdsWithin_univ]; exact ht))).2

end

/-! ## In charts -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma chartImageOn_subset (x : X) (s : Set X) : chartImageOn x s ⊆ chartImage x :=
  image_mono inter_subset_left

lemma mapsTo_cbackOn [RegularModel X 0] (x : X) (s : Set X) : MapsTo (chartInverse x)
    (chartImageOn x s) s := by
  rintro _ ⟨y,⟨hy,h⟩,rfl⟩
  rwa [chartInverse_fullChart hy]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma chartImageOn_slice (x : X) (s : Set X) (y : X) :
    Prod.mk (fullChart x y).1 ⁻¹' chartImageOn x s = coord x '' ((chartSource x ∩ leafSet y) ∩ s) := by
  ext z
  constructor
  · rintro ⟨w,⟨hw,h⟩,e⟩
    exact ⟨w, ⟨⟨hw,congrArg Prod.fst e⟩,h⟩, congrArg Prod.snd e⟩
  · rintro ⟨w,⟨⟨hw,hl⟩,h⟩,rfl⟩
    exact ⟨w, ⟨hw,h⟩, Prod.ext hl rfl⟩

section
variable [RegularModel X 1]

private lemma eventually_cposOn (hy : y ∈ chartSource x) :
    ∀ᶠ w in 𝓝[s] y, fullChart x w ∈ chartImageOn x s := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((isOpen_chartSource x).mem_nhds hy)] with w h hw
  exact ⟨w,⟨hw,h⟩,rfl⟩

lemma uniqueDiffWithinLeaf_fullChart_iff (hy : y ∈ chartSource x) : UniqueDiffWithinLeaf
    (chartImageOn x s) (fullChart x y) ↔ UniqueDiffWithinLeaf s y := by
  constructor
  · intro h
    have hb := RegularModel.smoothOn_chartInverse (n := 1) x (fullChart x y) ⟨_,hy,rfl⟩
    rw [← chartInverse_fullChart hy]
    refine (hb.mono (chartImageOn_subset x s)).uniqueDiffWithinLeaf_target h ?_
      (eventually_mem_nhdsWithin.mono (mapsTo_cbackOn x s))
    rw [diffWithin_mono_uniqueDiffWithinLeaf h hb (mem_of_superset self_mem_nhdsWithin (chartImageOn_subset ..))]
    exact (coordDiff x hy).symm.surjective
  · exact fun h => (smoothAt_fullChart hy).uniqueDiffWithinLeaf_target h (coordDiff x hy).surjective
      (eventually_cposOn hy)

variable [CompleteSpace E]

lemma insideWithin_fullChart_iff (hy : y ∈ chartSource x) : InsideWithin (chartImageOn x s)
    (fullChart x y) ↔ InsideWithin s y := by
  constructor
  · intro h
    have hb := RegularModel.smoothOn_chartInverse (n := 1) x (fullChart x y) ⟨_,hy,rfl⟩
    rw [← chartInverse_fullChart hy]
    refine (hb.mono (chartImageOn_subset x s)).insideWithin_target h ?_
      (eventually_mem_nhdsWithin.mono (mapsTo_cbackOn x s))
    rw [diffWithin_mono_uniqueDiffWithinLeaf h.uniqueDiffWithinLeaf hb (mem_of_superset self_mem_nhdsWithin (chartImageOn_subset ..))]
    exact (coordDiff x hy).symm.surjective
  · exact fun h => (smoothAt_fullChart hy).insideWithin_target h (coordDiff x hy).surjective
      (eventually_cposOn hy)

omit [CompleteSpace E] in
lemma uniqueDiffWithinLeaf_iff_coord (hy : y ∈ chartSource x) :
    UniqueDiffWithinLeaf s y ↔ UniqueDiffWithinAt ℝ (coord x '' ((chartSource x ∩ leafSet y) ∩ s)) (coord x y) := by
  rw [← uniqueDiffWithinLeaf_fullChart_iff hy, uniqueDiffWithinLeaf_param, chartImageOn_slice, uniqueDiffWithinLeaf_selfModel]
  rfl

lemma insideWithin_iff_coord (hy : y ∈ chartSource x) :
    InsideWithin s y ↔ coord x '' ((chartSource x ∩ leafSet y) ∩ s) ∈ 𝓝 (coord x y) := by
  rw [← insideWithin_fullChart_iff hy, insideWithin_param, chartImageOn_slice, insideWithin_selfModel]
  rfl

lemma inside_iff (x y : X) (hy : y ∈ chartSource x) :
    Inside y ↔ coord x '' (chartSource x ∩ leafSet y) ∈ 𝓝 (coord x y) := by
  rw [← insideWithin_univ, insideWithin_iff_coord hy, inter_univ]

lemma inside_iff_plain [Unparameterized X] (hy : y ∈ chartSource x) :
    Inside y ↔ leafTarget x ∈ 𝓝 (coord x y) := by
  rw [inside_iff x y hy, leafTarget, leafSet_plain, leafSet_plain]

lemma Inside.eventually_leaf (hx : Inside x) : ∀ᶠ y in 𝓝[leafSet x] x, Inside y := by
  have he : ∀ᶠ y in 𝓝 x, leafTarget x ∈ 𝓝 (coord x y) :=
    (continuousAt_coord (mem_chartSource x)).eventually (eventually_eventually_nhds.mpr hx)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (chartSource_mem x)] with y h hl hy
  have := leafSet_eq_of_mem hl
  rwa [inside_iff x y hy, this]

lemma isOpen_inside [Unparameterized X] : IsOpen {x : X | Inside x} :=
  isOpen_iff_mem_nhds.mpr fun x hx => by
    have := Inside.eventually_leaf hx
    rwa [leafSet_plain, nhdsWithin_univ] at this

lemma inside_leaf_mem_closure (x : X) : x ∈ closure ({y | Inside y} ∩ leafSet x) := by
  have hc : coord x x ∈ closure (interior (leafTarget x)) :=
    RegularModel.denseInterior 0 x x (mem_leafTarget x)
  have hd := ((continuousOn_inverseCoord x _ (mem_leafTarget x)).mono interior_subset).mem_closure_image hc
  rw [inverseCoord_coord_self] at hd
  refine closure_mono ?_ hd
  rintro _ ⟨z,hz,rfl⟩
  have hz' := interior_subset hz
  rcases hz' with ⟨y,⟨hy,hl⟩,rfl⟩
  rw [inverseCoord_coord hy hl]
  refine ⟨(inside_iff x y hy).mpr ?_,hl⟩
  have := leafSet_eq_of_mem hl
  rw [this]
  exact mem_interior_iff_mem_nhds.mp hz

lemma dense_inside : Dense {x : X | Inside x} :=
  fun x => closure_mono inter_subset_left (inside_leaf_mem_closure x)

lemma Boundaryless.isOpen_leafTarget [Boundaryless X] (x : X) : IsOpen (leafTarget x) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨y,⟨hy,hl⟩,rfl⟩
  have := leafSet_eq_of_mem hl
  have h := (inside_iff x y hy).mp (Boundaryless.inside y)
  rw [this] at h; exact h

end

end Yamabe.Manifolds

end

end

end OAI
