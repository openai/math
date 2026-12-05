module
public import OAI.Yamabe.Manifolds.Thickness

namespace OAI

/-!
# Submanifolds as subtypes with unchanged model

The low-priority subtype `Model` reduces chart targets and
invariants to those on subsets (`leafTarget_subtype`, `inside_subtype`,
`uniqueDiffOnLeaves_subtype`, `diff_restrict`, etc.).

Use `reg_subtype_open` for open subsets and `reg_subtype` for
uniquely differentiable subsets with dense interior in plain manifolds.
-/

public section

open Set Filter Topology
namespace Yamabe.Manifolds

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞} {s : Set X}

/-! ## Charts -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma coord_subtype (x : s) : coord x = coord x.val ∘ Subtype.val := rfl

section
variable [RegularModel X 0]

lemma mem_chartSource_subtype {x y : s} : y ∈ chartSource x ↔ y.val ∈ chartSource x.val := by
  classical
  change (if Model.mark x.val y.val = y.val then y else x) = y ↔
    Model.mark x.val y.val = y.val
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by rintro rfl; exact h (mem_chartSource _)) h

lemma chartSource_subtype (x : s) : chartSource x = Subtype.val ⁻¹' chartSource x.val :=
  Set.ext fun _ => mem_chartSource_subtype

lemma chartImage_subtype (x : s) : chartImage x = chartImageOn x.val s := by
  apply Set.ext; intro
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.val, ⟨mem_chartSource_subtype.mp hy, y.2⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hys⟩, rfl⟩
    exact ⟨⟨y,hys⟩, mem_chartSource_subtype.mpr hy, rfl⟩

lemma chartInverse_subtype {x : s} {p} (hp : p ∈ chartImage x) :
    (chartInverse x p).val = chartInverse x.val p := by
  classical
  have : chartInverse x.val p ∈ s := mapsTo_cbackOn _ _ (by rwa [chartImage_subtype] at hp)
  change (if h : chartInverse x.val p ∈ s then (⟨_,h⟩ : s) else x).val = _
  rw [dite_eq_left this]

lemma inverseCoord_subtype {x : s} {z} (hz : z ∈ leafTarget x) :
    (inverseCoord x z).val = inverseCoord x.val z := by
  apply chartInverse_subtype (p := (Space.parameter x,z))
  rcases hz with ⟨y, ⟨hy,h⟩, rfl⟩
  exact ⟨y, hy, Prod.ext h rfl⟩

lemma coord_leafImage_subtype (x y : s) :
    coord x '' (chartSource x ∩ leafSet y) =
      coord x.val '' ((chartSource x.val ∩ leafSet y.val) ∩ s) := by
  apply Set.ext; intro
  constructor
  · rintro ⟨z, ⟨hz,h⟩, rfl⟩
    exact ⟨z.val, ⟨⟨mem_chartSource_subtype.mp hz,h⟩, z.2⟩, rfl⟩
  · rintro ⟨z, ⟨⟨hz,h⟩, hzs⟩, rfl⟩
    exact ⟨⟨z,hzs⟩, ⟨mem_chartSource_subtype.mpr hz, h⟩, rfl⟩

lemma leafTarget_subtype (x : s) : leafTarget x = leafTargetOn x.val s :=
  coord_leafImage_subtype x x

lemma leafTargetOn_subtype (x : s) (t : Set s) :
    leafTargetOn x t = leafTargetOn x.val (Subtype.val '' t) := by
  apply Set.ext; intro
  constructor
  · rintro ⟨y, ⟨⟨hy,h⟩, hyt⟩, rfl⟩
    exact ⟨y.val, ⟨⟨mem_chartSource_subtype.mp hy,h⟩, mem_image_of_mem _ hyt⟩, rfl⟩
  · rintro ⟨-, ⟨⟨hy,h⟩, y,hyt,rfl⟩, rfl⟩
    exact ⟨y, ⟨⟨mem_chartSource_subtype.mpr hy,h⟩, hyt⟩, rfl⟩

lemma inside_subtype {x : s} : Inside x ↔ InsideWithin s x.val := by
  rw [Inside, leafTarget_subtype]; rfl

lemma inside_subtype_iff [Unparameterized X] {x : s} : Inside x ↔ Inside x.val ∧ s ∈ 𝓝 x.val :=
  inside_subtype.trans insideWithin_iff_plain

lemma inside_subtype_iff_of_open (hs : IsOpen s) {x : s} : Inside x ↔ Inside x.val :=
  inside_subtype.trans ⟨InsideWithin.inside, fun h => h.within (hs.mem_nhds x.2)⟩

lemma full_subtype_open [Boundaryless X] (hs : IsOpen s) : Boundaryless s :=
  ⟨fun x => (inside_subtype_iff_of_open hs).mpr (Boundaryless.inside x.val)⟩

lemma insideWithin_subtype {x : s} {t} :
    InsideWithin t x ↔ InsideWithin (Subtype.val '' t) x.val := by
  rw [InsideWithin, leafTargetOn_subtype]; rfl

lemma uniqueDiffWithinLeaf_subtype {x : s} {t} : UniqueDiffWithinLeaf t x ↔ UniqueDiffWithinLeaf
    (Subtype.val '' t) x.val := by
  rw [UniqueDiffWithinLeaf, leafTargetOn_subtype]; rfl

lemma uniqueDiffOnLeaves_subtype {t : Set s} : UniqueDiffOnLeaves t ↔ UniqueDiffOnLeaves
    (Subtype.val '' t) := by
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    exact uniqueDiffWithinLeaf_subtype.mp (h.uniqueDiffWithinLeaf hx)
  · exact fun h _ hx => uniqueDiffWithinLeaf_subtype.mpr (h.uniqueDiffWithinLeaf (mem_image_of_mem _ hx))

lemma uniqueDiffOnLeaves_of_reg_subtype (s : Set X) [RegularModel s 0] : UniqueDiffOnLeaves s := by
  simpa using uniqueDiffOnLeaves_subtype.mp (uniqueDiffOnLeaves_univ (X := s))

end

/-! ## Differential -/

section
variable {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma diffWithin_coe_subtype (f : Y → s) (u) (y) :
    diffWithin (fun y => (f y).val) u y = diffWithin f u y := rfl

lemma diffWithin_subtype_val [RegularModel s 0] {x : s} {t}
    (hx : x ∈ t) (ht : UniqueDiffOnLeaves t) :
    diffWithin Subtype.val t x = .id ℝ E := diffWithin_id hx ht

lemma diff_subtype_val [RegularModel s 0] (x : s) : diff Subtype.val x = .id ℝ E := diff_id x

variable [RegularModel X 0]

lemma diffWithin_restrict (f : X → Y) (t : Set s) (x : s) :
    diffWithin (s.domRestrict f) t x = diffWithin f (Subtype.val '' t) x.val := by
  unfold diffWithin
  rw [← leafTargetOn_subtype]
  apply fderivWithin_congr
  · exact fun _ hz => congrArg (coord (f x.val) ∘ f)
      (inverseCoord_subtype (leafTargetOn_subset _ _ hz))
  · exact congrArg (coord (f x.val) ∘ f) <| inverseCoord_subtype <| by
      rw [leafTarget_subtype]
      exact mem_leafTargetOn x.2

lemma diff_restrict (f : X → Y) (x : s) :
    diff (s.domRestrict f) x = diffWithin f s x.val := by
  rw [diff, diffWithin_restrict]; simp

end

/-! ## Regularity -/

private lemma leaf_image_mem [RegularModel X 0] {x y z : X} (hz : z ∈ chartSource x ∩ leafSet y)
    (hs : s ∈ 𝓝[leafSet y] z) :
    coord x '' ((chartSource x ∩ leafSet y) ∩ s) ∈
      𝓝[coord x '' (chartSource x ∩ leafSet y)] (coord x z) := by
  let t := coord x '' (chartSource x ∩ leafSet y)
  let mk := Prod.mk (β := E) (α := Param (Space.parameters X)) (Space.parameter y)
  have he : ∀ w ∈ chartSource x ∩ leafSet y, mk (coord x w) = fullChart x w :=
    fun _ hw => Prod.ext (Eq.symm hw.2) rfl
  have h : Tendsto mk (𝓝[t] (coord x z)) (𝓝[chartImage x] (fullChart x z)) := by
    rw [← he _ hz]
    apply (continuous_const.prodMk continuous_id).continuousAt.continuousWithinAt.tendsto_nhdsWithin
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨w,hw.1,(he w hw).symm⟩
  have hg : Tendsto (chartInverse x ∘ mk) (𝓝[t] (coord x z)) (𝓝 z) := by
    have h' := (RegularModel.smoothOn_chartInverse (n := 0) x).continuousOn _ ⟨_,hz.1,rfl⟩
    rw [ContinuousWithinAt, chartInverse_fullChart hz.1] at h'
    exact h'.comp h
  rw [mem_nhdsWithin_iff_eventually] at hs
  filter_upwards [hg.eventually hs, self_mem_nhdsWithin] with _ hw' he
  rcases he with ⟨w,hw,rfl⟩
  rw [Function.comp_apply, he _ hw, chartInverse_fullChart hw.1] at hw'
  exact ⟨w,⟨hw,hw' hw.2⟩,rfl⟩

private lemma reg_subtype_aux [RegularModel X n]
    (hu : ∀ x y, UniqueDiffOn ℝ (coord x '' ((chartSource x ∩ leafSet y) ∩ s)))
    (hd : ∀ x ∈ s, x ∈ closure {w ∈ leafSet x | s ∈ 𝓝[leafSet x] w}) : RegularModel s n := by
  have := reg_zero X n
  constructor
  · exact fun _ => mem_chartSource_subtype.mpr (mem_chartSource _)
  · intro x; rw [chartSource_subtype]; exact (isOpen_chartSource _).preimage continuous_subtype_val
  · intro x y hy
    apply Subtype.ext
    rw [chartInverse_subtype (show fullChart x y ∈ chartImage x from ⟨y,hy,rfl⟩)]
    exact chartInverse_fullChart (mem_chartSource_subtype.mp hy)
  · exact fun x => (RegularModel.smoothOn_coord x.val).comp smooth_subtype_val.smoothOn
      (fun _ hy => mem_chartSource_subtype.mp hy)
  · intro x
    rw [smoothOn_subtype_iff]
    have hs : chartImage x ⊆ chartImage (X := X) x.val := by rw [chartImage_subtype]; exact chartImageOn_subset ..
    exact ((RegularModel.smoothOn_chartInverse x.val).mono hs).congr fun _ hp => chartInverse_subtype hp
  · intro x y; rw [coord_leafImage_subtype]; exact hu _ _
  · intro x y
    rw [coord_leafImage_subtype]
    generalize x.val = a; generalize y.val = b
    rintro _ ⟨z,⟨hz,hzs⟩,rfl⟩
    have hd' := hd z hzs
    rw [leafSet_eq_of_mem hz.2, mem_closure_iff_frequently] at hd'
    have hh := hd'.and_eventually (eventually_mem_set.mpr ((isOpen_chartSource _).mem_nhds hz.1))
    rw [← closure_closure]
    refine closure_mono ?_ ((continuousAt_coord hz.1).continuousWithinAt.mem_closure_image
      (mem_closure_iff_frequently.mpr hh))
    rintro _ ⟨w,⟨⟨hl,hws⟩,hw⟩,rfl⟩
    obtain ⟨u,ho,hw',hu⟩ := mem_nhdsWithin.mp (leaf_image_mem ⟨hw,hl⟩ hws)
    have hd'' := RegularModel.denseInterior 0 a b ⟨w,⟨hw,hl⟩,rfl⟩
    refine closure_mono (interior_mono hu) ?_
    rw [interior_inter, ho.interior_eq]
    exact ho.inter_closure ⟨hw',hd''⟩

/-- Use when `s` is relatively open on each leaf, e.g. a leaf. -/
lemma reg_subtype_leaf_open [RegularModel X n] (hs : ∀ x ∈ s, s ∈ 𝓝[leafSet x] x) :
    RegularModel s n := by
  have := reg_zero X n
  refine reg_subtype_aux ?_ (fun x hx => subset_closure ⟨rfl, hs x hx⟩)
  rintro x y _ ⟨z,⟨hz,hzs⟩,rfl⟩
  rw [← uniqueDiffWithinLeaf_selfModel]
  exact (uniqueDiffWithinLeaf_selfModel.mpr (RegularModel.uniqueDiff 0 x y _ ⟨z,hz,rfl⟩)).mono_of_mem
    (leaf_image_mem hz (by rw [← leafSet_eq_of_mem hz.2]; exact hs z hzs))

lemma reg_subtype_open [RegularModel X n] (hs : IsOpen s) : RegularModel s n :=
  reg_subtype_leaf_open fun _ hx => mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hx)

lemma reg_subtype_leaf [RegularModel X 1] [RegularModel X n] (hs : UniqueDiffOnLeaves s)
    (hd : ∀ x ∈ s, x ∈ closure {w ∈ leafSet x | s ∈ 𝓝[leafSet x] w}) : RegularModel s n := by
  refine reg_subtype_aux ?_ hd
  intro x y
  rw [inter_assoc, inter_comm _ s]
  exact (((hs.inter_leafSet y).inter_left (isOpen_chartSource x)).image_coord inter_subset_left).uniqueDiffOn

lemma reg_subtype [RegularModel X 1] [RegularModel X n] [Unparameterized X]
    (hs : UniqueDiffOnLeaves s) (hd : s ⊆ closure (interior s)) : RegularModel s n := by
  refine reg_subtype_leaf hs ?_
  intro x hx; rw [leafSet_plain]
  refine closure_mono ?_ (hd hx)
  exact fun _ hy => ⟨mem_univ _, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hy)⟩

end Yamabe.Manifolds

end

end OAI
