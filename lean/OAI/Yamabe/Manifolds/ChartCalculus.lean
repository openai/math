module
public import OAI.Yamabe.Manifolds.Space.Basic
public import OAI.Yamabe.Manifolds.Model

namespace OAI

/-!
# Differentiation in local coordinates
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

section
omit [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma fullChart_apply (x y : X) :
    fullChart x y = (Param.mk (Space.parameter y), coord x y) := rfl

lemma inverseCoord_eq (x : X) :
    inverseCoord x = fromCoords x (Param.mk (Space.parameter x)) := rfl

lemma leafTargetOn_mono (x : X) : Monotone (leafTargetOn x) :=
  fun _ _ h => image_mono (inter_subset_inter_right _ h)

lemma leafTargetOn_univ (x : X) : leafTargetOn x univ = leafTarget x := by
  rw [leafTargetOn, inter_univ, leafTarget]

lemma leafTargetOn_subset (x : X) (s : Set X) : leafTargetOn x s ⊆ leafTarget x :=
  image_mono inter_subset_left

lemma chartSource_selfModel (z : F) : chartSource z = univ :=
  eq_univ_of_forall (fun _ => rfl)

end

lemma leafSet_plain [Unparameterized X] (x : X) : leafSet x = univ :=
  eq_univ_of_forall fun _ => Unparameterized.leaf _ _

lemma leafTargetOn_selfModel (z : E) (t : Set E) : leafTargetOn z t = t := by
  rw [leafTargetOn, chartSource_selfModel, leafSet_plain, univ_inter, univ_inter]
  exact image_id _

lemma leafTarget_selfModel (z : E) :
    leafTarget z = univ := by rw [← leafTargetOn_univ, leafTargetOn_selfModel]

lemma uniqueDiffWithinLeaf_selfModel {z : E} {t : Set E} :
    UniqueDiffWithinLeaf t z ↔ UniqueDiffWithinAt ℝ t z := by
  rw [UniqueDiffWithinLeaf, leafTargetOn_selfModel]; rfl

lemma uniqueDiffOnLeaves_selfModel {t : Set E} : UniqueDiffOnLeaves t ↔ UniqueDiffOn ℝ t :=
  forall₂_congr fun _ _ => uniqueDiffWithinLeaf_selfModel

alias ⟨UniqueDiffOnLeaves.uniqueDiffOn, uniqueDiffOnLeaves_of_uniqueDiffOn⟩ := uniqueDiffOnLeaves_selfModel

instance (priority := 20) Boundaryless.self : Boundaryless E :=
  ⟨fun z => by rw [Inside, leafTarget_selfModel]; exact univ_mem⟩

lemma diffWithin_selfModel (f : E → F) (t : Set E) (z : E) :
    diffWithin f t z = fderivWithin ℝ f t z := by
  rw [diffWithin, leafTargetOn_selfModel]
  rfl

lemma diff_selfModel (f : E → F) (z : E) : diff f z = fderiv ℝ f z := by
  rw [diff, diffWithin_selfModel, fderivWithin_univ]

section
variable [RegularModel X 0]

lemma mem_chartSource (x : X) : x ∈ chartSource x := RegularModel.mem 0 _

lemma isOpen_chartSource (x : X) : IsOpen (chartSource x) := RegularModel.isOpen 0 _

lemma chartSource_mem (x : X) : chartSource x ∈ 𝓝 x :=
    (isOpen_chartSource x).mem_nhds (mem_chartSource x)

lemma chartInverse_fullChart (hy : y ∈ chartSource x) : chartInverse x (fullChart x y) = y :=
  RegularModel.leftInv 0 x hy

lemma fullChart_chartInverse {p} (hp : p ∈ chartImage x) : fullChart x (chartInverse x p) = p := by
  rcases hp with ⟨y,hy,rfl⟩
  rw [chartInverse_fullChart hy]

lemma mapsTo_chartInverse (x : X) : MapsTo (chartInverse x) (chartImage x) (chartSource x) := by
  rintro _ ⟨y,hy,rfl⟩
  rwa [chartInverse_fullChart hy]

lemma mem_leafTargetOn (hx : x ∈ s) : coord x x ∈ leafTargetOn x s :=
  ⟨x, ⟨⟨mem_chartSource x,rfl⟩,hx⟩, rfl⟩

lemma mem_leafTarget (x : X) : coord x x ∈ leafTarget x :=
  ⟨x, ⟨mem_chartSource x,rfl⟩, rfl⟩

lemma back_coord (hy : y ∈ chartSource x) :
    fromCoords x (Param.mk (Space.parameter y)) (coord x y) = y := chartInverse_fullChart hy

lemma inverseCoord_coord (hy : y ∈ chartSource x) (hl : SameLeaf y x) :
    inverseCoord x (coord x y) = y := by
  unfold SameLeaf at hl
  rw [inverseCoord, ← hl]
  exact back_coord hy

lemma inverseCoord_coord_self (x : X) : inverseCoord x (coord x x) = x :=
  inverseCoord_coord (mem_chartSource x) rfl

lemma inverseCoord_coord_plain [Unparameterized X] (hy : y ∈ chartSource x) : inverseCoord x
    (coord x y) = y :=
  inverseCoord_coord hy (Unparameterized.leaf ..)

lemma coord_inverseCoord {z} (hz : z ∈ leafTarget x) : coord x (inverseCoord x z) = z := by
  rcases hz with ⟨y,⟨hy,hl⟩,rfl⟩
  rw [inverseCoord_coord hy hl]

lemma mapsTo_inverseCoord (x : X) : MapsTo (inverseCoord x) (leafTarget x)
    (chartSource x ∩ leafSet x) := by
  rintro _ ⟨y,hy,rfl⟩
  rwa [inverseCoord_coord hy.1 hy.2]

lemma mapsTo_invcoordOn (x : X) (s : Set X) : MapsTo (inverseCoord x) (leafTargetOn x s) s := by
  rintro _ ⟨y,⟨⟨hy,hl⟩,hy'⟩,rfl⟩
  rwa [inverseCoord_coord hy hl]

lemma leafTargetOn_eq (x : X) (s : Set X) :
    leafTargetOn x s = leafTarget x ∩ inverseCoord x ⁻¹' s := by
  refine Subset.antisymm (subset_inter (leafTargetOn_subset ..) (mapsTo_invcoordOn ..)) ?_
  rintro z ⟨hz,h⟩
  exact ⟨_, ⟨mapsTo_inverseCoord _ hz,h⟩, coord_inverseCoord hz⟩

lemma uniqueDiffOn_leafTarget (x : X) : UniqueDiffOn ℝ (leafTarget x) :=
  RegularModel.uniqueDiff 0 _ _

lemma uniqueDiffOnLeaves_leafTarget (x : X) : UniqueDiffOnLeaves (leafTarget x) :=
    uniqueDiffOnLeaves_of_uniqueDiffOn (uniqueDiffOn_leafTarget x)

lemma uniqueDiffOnLeaves_univ : UniqueDiffOnLeaves (univ : Set X) := fun x _ => by
  rw [UniqueDiffWithinLeaf, leafTargetOn_univ]
  exact uniqueDiffOn_leafTarget x _ (mem_leafTarget x)

end

/-! ## Regularity levels -/

lemma RegularModel.mono (h : RegularModel X n) (hm : m ≤ n) : RegularModel X m :=
  { h with
    smoothOn_coord := fun x => (RegularModel.smoothOn_coord x).of_le hm
    smoothOn_chartInverse := fun x => (RegularModel.smoothOn_chartInverse x).of_le hm }

lemma reg_of_le (hm : m ≤ n) [RegularModel X n] : RegularModel X m :=
  RegularModel.mono inferInstance hm

variable (X n) in
lemma reg_zero [RegularModel X n] : RegularModel X 0 := reg_of_le (show 0 ≤ n from zero_le)

instance (priority := 4) [RegularModel X ⊤] : RegularModel X n := reg_of_le le_top
instance (priority := 3) [RegularModel X 1] : RegularModel X 0 := reg_zero X 1
instance (priority := 3) [RegularModel X 2] : RegularModel X 1 :=
    reg_of_le (show 1 ≤ (2 : ℕ∞) by decide)
instance (priority := 3) [RegularModel X 3] : RegularModel X 2 :=
    reg_of_le (show 2 ≤ (3 : ℕ∞) by decide)

instance (priority := 20) RegularModel.self : RegularModel E n where
  mem _ := rfl
  isOpen _ := by rw [chartSource_selfModel]; exact isOpen_univ
  leftInv _ _ _ := rfl
  smoothOn_coord _ _ _ := smoothWithin_id
  smoothOn_chartInverse _ _ _ := smoothWithin_id.snd
  uniqueDiff z w := by
    rw [chartSource_selfModel, leafSet_plain, univ_inter]
    change UniqueDiffOn ℝ (id '' _)
    rw [image_id]
    exact uniqueDiffOn_univ
  denseInterior z w := by
    rw [chartSource_selfModel, leafSet_plain, univ_inter, show coord z = id from rfl,
      image_id, interior_univ]
    exact subset_closure

/-! ## Chart smoothness -/

section
variable [RegularModel X n]

lemma smoothAt_coord (hy : y ∈ chartSource x) : SmoothAt n (coord x) y :=
  (RegularModel.smoothOn_coord x y hy).smoothAt ((RegularModel.isOpen n x).mem_nhds hy)

lemma smoothAt_coord_self (x : X) : SmoothAt n (coord x) x :=
  smoothAt_coord (RegularModel.mem n x)

lemma smoothAt_fullChart (hy : y ∈ chartSource x) : SmoothAt n (fullChart x) y :=
  (smooth_pos y).smoothWithin.prodMk (smoothAt_coord hy).smoothWithin

lemma smoothOn_fullChart (x : X) : SmoothOn n (fullChart x) (chartSource x) :=
  fun _ hy => (smoothAt_fullChart hy).smoothWithin

lemma smoothOn_inverseCoord (x : X) : SmoothOn n (inverseCoord x) (leafTarget x) := by
  let f : E → Param (Space.parameters X) × E := fun z => (Space.parameter x, z)
  have hm : MapsTo f (leafTarget x) (chartImage x) := by
    rintro _ ⟨y,⟨hy,h⟩,rfl⟩
    exact ⟨y, hy, Prod.ext h rfl⟩
  exact fun z hz => (RegularModel.smoothOn_chartInverse x (f z) (hm hz)).comp (smoothWithin_const.prodMk smoothWithin_id) hm

lemma smoothWithin_inverseCoord (x : X) : SmoothWithin n (inverseCoord x) (leafTarget x)
    (coord x x) := by
  have := reg_zero X n
  exact smoothOn_inverseCoord x _ (mem_leafTarget x)

end

/-! ## Neighborhoods -/

section
variable [RegularModel X 0] {t : Set X}

lemma continuousAt_coord (hy : y ∈ chartSource x) : ContinuousAt (coord x) y :=
  (smoothAt_coord (n := 0) hy).continuousAt

lemma continuousAt_fullChart (hy : y ∈ chartSource x) : ContinuousAt (fullChart x) y :=
  (smoothAt_fullChart (n := 0) hy).continuousAt

lemma continuousOn_coord (x : X) : ContinuousOn (coord x) (chartSource x) :=
  fun _ hy => (continuousAt_coord hy).continuousWithinAt

lemma continuousOn_inverseCoord (x : X) : ContinuousOn (inverseCoord x) (leafTarget x) :=
  fun _ hz => (smoothOn_inverseCoord (n := 0) x _ hz).continuousWithinAt

lemma tendsto_inverseCoord (x : X) : Tendsto (inverseCoord x) (𝓝[leafTarget x] (coord x x))
    (𝓝 x) := by
  have h := continuousOn_inverseCoord x _ (mem_leafTarget x)
  rwa [ContinuousWithinAt, inverseCoord_coord_self] at h

lemma tendsto_invcoordOn (x : X) (s : Set X) :
    Tendsto (inverseCoord x) (𝓝[leafTargetOn x s] (coord x x)) (𝓝[s] x) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((tendsto_inverseCoord x).mono_left (nhdsWithin_mono _ (leafTargetOn_subset ..)))
    (mem_of_superset self_mem_nhdsWithin (mapsTo_invcoordOn ..))

lemma leafTargetOn_mem (h : t ∈ 𝓝[s] x) :
    leafTargetOn x t ∈ 𝓝[leafTargetOn x s] (coord x x) := by
  rw [leafTargetOn_eq x t]
  exact inter_mem (mem_of_superset self_mem_nhdsWithin (leafTargetOn_subset ..))
    (tendsto_invcoordOn x s h)

lemma leafTargetOn_mono_nhds (h : 𝓝[s] x ≤ 𝓝[t] x) :
    𝓝[leafTargetOn x s] (coord x x) ≤ 𝓝[leafTargetOn x t] (coord x x) :=
  nhdsWithin_le_of_mem (leafTargetOn_mem (h self_mem_nhdsWithin))

lemma leafTargetOn_congr (h : s =ᶠ[𝓝 x] t) :
    leafTargetOn x s =ᶠ[𝓝 (coord x x)] leafTargetOn x t := by
  rw [← nhdsWithin_eq_iff_eventuallyEqSet] at *
  exact le_antisymm (leafTargetOn_mono_nhds h.le) (leafTargetOn_mono_nhds h.ge)

lemma tendsto_coordOn [Unparameterized X] (x : X) (s : Set X) :
    Tendsto (coord x) (𝓝[s] x) (𝓝[leafTargetOn x s] (coord x x)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (continuousAt_coord (mem_chartSource x)).continuousWithinAt
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (chartSource_mem x), self_mem_nhdsWithin]
      with y hy hy'
    exact ⟨_, ⟨⟨hy,Unparameterized.leaf ..⟩,hy'⟩, rfl⟩

lemma tendsto_coord [Unparameterized X] (x : X) :
    Tendsto (coord x) (𝓝 x) (𝓝[leafTarget x] (coord x x)) := by
  simpa only [nhdsWithin_univ, leafTargetOn_univ] using tendsto_coordOn x univ

end

/-! ## Unique differentiation -/

lemma UniqueDiffOnLeaves.uniqueDiffWithinLeaf (h : UniqueDiffOnLeaves s) (hx : x ∈ s) :
    UniqueDiffWithinLeaf s x := h x hx

lemma UniqueDiffWithinLeaf.mono {t : Set X} (hs : UniqueDiffWithinLeaf s x) (hst : s ⊆ t) :
    UniqueDiffWithinLeaf t x :=
  UniqueDiffWithinAt.mono hs (leafTargetOn_mono _ hst)

lemma UniqueDiffOnLeaves.union {t : Set X} (hs : UniqueDiffOnLeaves s)
    (ht : UniqueDiffOnLeaves t) : UniqueDiffOnLeaves (s ∪ t) :=
  fun _ hx => hx.elim
    (fun h => (hs.uniqueDiffWithinLeaf h).mono subset_union_left)
    (fun h => (ht.uniqueDiffWithinLeaf h).mono subset_union_right)

lemma uniqueDiffOnLeaves_iUnion {ι : Sort*} {s : ι → Set X}
    (h : ∀ i, UniqueDiffOnLeaves (s i)) : UniqueDiffOnLeaves (⋃ i, s i) := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact ((h i).uniqueDiffWithinLeaf hi).mono (subset_iUnion _ i)

section
variable [RegularModel X 0] {t : Set X}

lemma UniqueDiffWithinLeaf.mono_of_mem (hs : UniqueDiffWithinLeaf s x) (h : t ∈ 𝓝[s] x) :
    UniqueDiffWithinLeaf t x :=
  UniqueDiffWithinAt.mono_nhds hs (nhdsWithin_le_of_mem (leafTargetOn_mem h))

lemma uniqueDiffWithinLeaf_of_mem (hs : s ∈ 𝓝 x) : UniqueDiffWithinLeaf s x :=
  (uniqueDiffOnLeaves_univ.uniqueDiffWithinLeaf (mem_univ _)).mono_of_mem (mem_nhdsWithin_of_mem_nhds hs)

lemma uniqueDiffOnLeaves_of_isOpen (hs : IsOpen s) : UniqueDiffOnLeaves s :=
  fun _ hx => uniqueDiffWithinLeaf_of_mem (hs.mem_nhds hx)

lemma UniqueDiffOnLeaves.mono_of_mem (hs : UniqueDiffOnLeaves s)
    (h : ∀ x ∈ t, x ∈ s ∧ t ∈ 𝓝[s] x) : UniqueDiffOnLeaves t :=
  fun _ hx => (hs.uniqueDiffWithinLeaf (h _ hx).1).mono_of_mem (h _ hx).2

lemma UniqueDiffOnLeaves.inter (hs : UniqueDiffOnLeaves s) (ht : IsOpen t) : UniqueDiffOnLeaves
    (s ∩ t) :=
  hs.mono_of_mem fun _ hx => ⟨hx.1, inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (ht.mem_nhds hx.2))⟩

lemma UniqueDiffOnLeaves.inter_left (ht : UniqueDiffOnLeaves t) (hs : IsOpen s) :
    UniqueDiffOnLeaves (s ∩ t) :=
  inter_comm t s ▸ ht.inter hs

lemma uniqueDiffOnLeaves_chartSource (x : X) : UniqueDiffOnLeaves (chartSource x) :=
    uniqueDiffOnLeaves_of_isOpen (isOpen_chartSource _)

lemma uniqueDiffOnLeaves_leafSet (x : X) : UniqueDiffOnLeaves (leafSet x) := by
  intro y hy
  have e : leafTargetOn y (leafSet x) = leafTarget y := by
    rw [leafTargetOn, leafTarget, inter_eq_left.mpr]
    rintro z ⟨-,h⟩
    exact Eq.trans h hy
  rw [UniqueDiffWithinLeaf,e]
  exact uniqueDiffOn_leafTarget y _ (mem_leafTarget y)

end

/-! ## The differential -/

variable {f : X → Y}

lemma diffWithin_const (c : Y) (s : Set X) (x : X) :
    diffWithin (fun _ => c) s x = 0 := by
  change fderivWithin ℝ (Function.const E (coord c c)) _ _ = 0
  rw [fderivWithin_const]; rfl

lemma diff_const (c : Y) (x : X) : diff (fun _ => c) x = 0 := diffWithin_const ..

lemma diffWithin_eq {L : E →L[ℝ] F} (hs : UniqueDiffWithinLeaf s x)
    (h : HasFDerivWithinAt (coord (f x) ∘ f ∘ inverseCoord x) L (leafTargetOn x s) (coord x x)) :
    diffWithin f s x = L :=
  h.fderivWithin hs

section
variable [RegularModel X 0]

lemma diffWithin_id_uniqueDiffWithinLeaf (hs : UniqueDiffWithinLeaf s x) :
    diffWithin id s x = .id ℝ E :=
  diffWithin_eq hs <| (hasFDerivWithinAt_id ..).congr
    (fun _ hz => coord_inverseCoord (leafTargetOn_subset _ _ hz)) (coord_inverseCoord (mem_leafTarget x))

lemma diffWithin_id (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) : diffWithin id s x = .id ℝ E :=
  diffWithin_id_uniqueDiffWithinLeaf (hs.uniqueDiffWithinLeaf hx)

lemma diff_id (x : X) : diff id x = .id ℝ E := diffWithin_id (mem_univ x) uniqueDiffOnLeaves_univ

lemma diffWithin_congr_set (f : X → Y) {t} (h : s =ᶠ[𝓝 x] t) :
    diffWithin f s x = diffWithin f t x :=
  fderivWithin_congr_set (leafTargetOn_congr h)

lemma diffWithin_of_mem (f : X → Y) (hs : s ∈ 𝓝 x) :
    diffWithin f s x = diff f x :=
  diffWithin_congr_set f <| eventuallyEqSet_iff.mpr <| by
    filter_upwards [hs] with _ h
    exact iff_of_true h (mem_univ _)

lemma diffWithin_congr' {g} (h : f =ᶠ[𝓝[s] x] g) (hx : f x = g x) :
    diffWithin f s x = diffWithin g s x := by
  unfold diffWithin
  rw [hx]
  exact EventuallyEq.fderivWithin_eq
    (((tendsto_invcoordOn x s).eventually h).mono fun _ => congrArg (coord (g x)))
    (by simp only [Function.comp_apply, inverseCoord_coord_self, hx])

lemma diffWithin_congr {g} (hx : x ∈ s) (h : f =ᶠ[𝓝[s] x] g) :
    diffWithin f s x = diffWithin g s x :=
  diffWithin_congr' h (h.eq_of_nhdsWithin hx)

lemma diffWithin_congr_on {g} (hx : x ∈ s) (h : EqOn f g s) :
    diffWithin f s x = diffWithin g s x :=
  diffWithin_congr hx (mem_of_superset self_mem_nhdsWithin h)

lemma diff_congr {g} (h : f =ᶠ[𝓝 x] g) : diff f x = diff g x :=
  diffWithin_congr (mem_univ _) (h.filter_mono nhdsWithin_le_nhds)

lemma diff_coord_self (x : X) : diff (coord x) x = .id ℝ E := diff_id x

end

lemma SmoothWithin.comp_inverseCoord [RegularModel X n] {V : Type*} [TopologicalSpace V] [Space V]
    {f : X → V} (hf : SmoothWithin n f s x) :
    SmoothWithin n (f ∘ inverseCoord x) (leafTargetOn x s) (coord x x) := by
  have := reg_zero X n
  exact hf.comp_of_eq ((smoothWithin_inverseCoord x).mono (leafTargetOn_subset ..))
    (mapsTo_invcoordOn ..) (inverseCoord_coord_self x)

lemma SmoothWithin.inChart [RegularModel X n] [RegularModel Y n] (hf : SmoothWithin n f s x) :
    SmoothWithin n (coord (f x) ∘ f ∘ inverseCoord x) (leafTargetOn x s) (coord x x) :=
  ((smoothAt_coord_self (f x)).comp_smoothWithin hf).comp_inverseCoord

section
variable [RegularModel X 1] [RegularModel Y 1]

lemma SmoothWithin.hasFDerivWithinAt_inChart (hf : SmoothWithin 1 f s x) :
    HasFDerivWithinAt (coord (f x) ∘ f ∘ inverseCoord x) (diffWithin f s x)
      (leafTargetOn x s) (coord x x) :=
  (hf.inChart.contDiffWithinAt.differentiableWithinAt (by simp)).hasFDerivWithinAt

lemma diffWithin_mono_uniqueDiffWithinLeaf (hs : UniqueDiffWithinLeaf s x) {t}
    (hf : SmoothWithin 1 f t x) (hst : t ∈ 𝓝[s] x) :
    diffWithin f s x = diffWithin f t x :=
  diffWithin_eq hs (hf.hasFDerivWithinAt_inChart.mono_of_mem_nhdsWithin (leafTargetOn_mem hst))

lemma diffWithin_mono (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) {t} (hf : SmoothWithin 1 f t x)
    (hst : s ⊆ t) :
    diffWithin f s x = diffWithin f t x :=
  diffWithin_mono_uniqueDiffWithinLeaf (hs.uniqueDiffWithinLeaf hx) hf (mem_of_superset self_mem_nhdsWithin hst)

lemma diffWithin_eq_diff (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothAt 1 f x) :
    diffWithin f s x = diff f x :=
  diffWithin_mono hx hs hf (subset_univ _)

variable {t : Set Y}

/-- In chart representation, `f` stays in the leaf and its codomain set. -/
lemma SmoothWithin.eventually_inChart (hf : SmoothWithin 1 f s x)
    (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t) :
    ∀ᶠ z in 𝓝[leafTargetOn x s] (coord x x),
      (coord (f x) ∘ f ∘ inverseCoord x) z ∈ leafTargetOn (f x) t ∧
      inverseCoord (f x) ((coord (f x) ∘ f ∘ inverseCoord x) z) = f (inverseCoord x z) := by
  have h := tendsto_invcoordOn x s
  filter_upwards [self_mem_nhdsWithin, h.eventually hf.eventually_leaf, h.eventually hm,
    h.eventually (hf.continuousWithinAt.eventually (chartSource_mem (f x)))] with z hz hl ht hc
  have hl' := hl (mapsTo_inverseCoord x (leafTargetOn_subset x s hz)).2
  exact ⟨⟨_,⟨⟨hc,hl'⟩,ht⟩,rfl⟩, inverseCoord_coord hc hl'⟩

variable [RegularModel Z 1] {g : Y → Z}

/-- Chain rule at a point. No need for `UniqueDiffOnLeaves t`. -/
lemma diffWithin_comp_uniqueDiffWithinLeaf (hs : UniqueDiffWithinLeaf s x)
    (hg : SmoothWithin 1 g t (f x)) (hf : SmoothWithin 1 f s x)
    (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t) :
    diffWithin (g ∘ f) s x = (diffWithin g t (f x)).comp (diffWithin f s x) := by
  have he := hf.eventually_inChart hm
  have hd := hf.hasFDerivWithinAt_inChart
  have hd' := hg.hasFDerivWithinAt_inChart
  have e : (coord (f x) ∘ f ∘ inverseCoord x) (coord x x) = coord (f x) (f x) := by
    simp only [Function.comp_apply, inverseCoord_coord_self]
  rw [← e] at hd'
  have hcomp := hd'.comp_of_tendsto _ hd
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hd.continuousWithinAt (he.mono fun _ h => h.1))
  refine diffWithin_eq hs (hcomp.congr_of_eventuallyEq ?_ ?_)
  · exact he.mono fun _ h => congrArg (fun y => coord _ (g y)) h.2.symm
  · simp only [Function.comp_apply, inverseCoord_coord_self]

lemma diffWithin_comp' (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hg : SmoothWithin 1 g t (f x))
    (hf : SmoothWithin 1 f s x)
    (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t) :
    diffWithin (g ∘ f) s x = (diffWithin g t (f x)).comp (diffWithin f s x) :=
  diffWithin_comp_uniqueDiffWithinLeaf (hs.uniqueDiffWithinLeaf hx) hg hf hm

lemma diffWithin_comp (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hg : SmoothWithin 1 g t (f x))
    (hf : SmoothWithin 1 f s x)
    (hm : MapsTo f s t) :
    diffWithin (g ∘ f) s x = (diffWithin g t (f x)).comp (diffWithin f s x) :=
  diffWithin_comp' hx hs hg hf (mem_of_superset self_mem_nhdsWithin hm)

lemma diffWithin_comp_smoothAt (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hg : SmoothAt 1 g (f x)) (hf : SmoothWithin 1 f s x) :
    diffWithin (g ∘ f) s x = (diff g (f x)).comp (diffWithin f s x) :=
  diffWithin_comp hx hs hg hf (mapsTo_univ ..)

lemma diff_comp (hg : SmoothAt 1 g (f x)) (hf : SmoothAt 1 f x) :
    diff (g ∘ f) x = (diff g (f x)).comp (diff f x) :=
  diffWithin_comp_smoothAt (mem_univ x) uniqueDiffOnLeaves_univ hg hf

end

lemma diffWithin_inverseCoord_self [RegularModel X 0] (x : X) :
    diffWithin (inverseCoord x) (leafTarget x) (coord x x) = .id ℝ E := by
  rw [diffWithin, inverseCoord_coord_self, leafTargetOn_selfModel]
  change fderivWithin ℝ (coord x ∘ inverseCoord x) _ (coord x x) = _
  exact ((hasFDerivWithinAt_id ..).congr (fun _ hz => coord_inverseCoord hz)
    (coord_inverseCoord (mem_leafTarget x))).fderivWithin (uniqueDiffOn_leafTarget x _ (mem_leafTarget x))

end Yamabe.Manifolds

end

end

end OAI
