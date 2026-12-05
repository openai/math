module

public import OAI.Yamabe.Manifolds.AtlasCharts
public import OAI.Yamabe.Manifolds.AtlasLocalCharts
public import OAI.Yamabe.Manifolds.Model

namespace OAI

/-!
# Constructing manifolds from atlases

`BasedAtlas.space`, `.model`: the manifold given by a chart choice per point.
`SmoothAtlas.space`, `.model`: given by a covering atlas.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace Yamabe.Manifolds

universe u
variable {n : ℕ∞}

/-! ## Smooth charts -/

namespace Patch

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {p : Patch X Y} {x : X}

theorem Fits.refl [Space Y] (hp : p.Topological) : p.Fits n p :=
  smooth_id.smoothOn.congr (fun _ hy ↦ hp.right hy.1)

namespace Compatible

variable [Space X] [Space Y] [Space Z]

theorem smoothAt (h : p.Compatible n) (hx : x ∈ p.source) : SmoothAt n p.forward x :=
  h.smoothOn_forward.smoothAt (h.isOpen.mem_nhds hx)

theorem fits {q : Patch X Z} (h : p.Compatible n) (hq : q.Compatible n) : p.Fits n q :=
  hq.smoothOn_forward.comp (h.smoothOn_inverse.mono inter_subset_left) (fun _ hy ↦ hy.2)

theorem restr (h : p.Compatible n) {s : Set X} (hs : IsOpen s) : (p.restr s).Compatible n :=
  ⟨h.toTopological.restr hs, h.smoothOn_forward.mono inter_subset_left, h.smoothOn_inverse.mono (image_mono inter_subset_left)⟩

theorem trans {q : Patch Y Z} (h : p.Compatible n) (hq : q.Compatible n) :
    (p.trans q).Compatible n where
  toTopological := h.toTopological.trans hq.toTopological
  smoothOn_forward := hq.smoothOn_forward.comp (h.smoothOn_forward.mono inter_subset_left) (fun _ hx ↦ hx.2)
  smoothOn_inverse := by
    rw [tgt_trans]
    refine h.smoothOn_inverse.comp (hq.smoothOn_inverse.mono (image_mono inter_subset_right)) ?_
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    rwa [hq.left hy']

theorem localInverseWithin (h : p.Compatible n) (hx : x ∈ p.source) :
    LocalInverseWithin n p.forward p.inverse p.source p.tgt x :=
  ⟨hx, h.smoothOn_forward.smoothWithin hx, h.smoothOn_inverse.smoothWithin (p.maps_forward hx),
    eventually_nhdsWithin_of_forall (fun _ hz ↦ p.maps_forward hz),
    eventually_nhdsWithin_of_forall (fun _ hw ↦ h.maps_inverse hw),
    eventually_nhdsWithin_of_forall (fun _ hz ↦ h.left hz),
    eventually_nhdsWithin_of_forall (fun _ hw ↦ h.right hw)⟩

theorem localInverseAt (h : p.Compatible n) (hx : x ∈ p.source) (hy : p.tgt ∈ 𝓝 (p.forward x)) :
    LocalInverseAt n p.forward p.inverse x :=
  (h.localInverseWithin hx).localInverseAt (h.isOpen.mem_nhds hx) hy

end Compatible

theorem Topological.regular_of_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Patch X E} (h : p.Topological) (ht : IsOpen p.tgt) :
    p.Regular :=
  ⟨h, ht.uniqueDiffOn, by rw [ht.interior_eq]; exact subset_closure⟩

end Patch

/-! ## The model associated to a patch assignment -/

section
variable {X E : Type*} [TopologicalSpace X] [Space X]

/-- The model given by a choice of patches per point, atop an existing space. -/
@[implicit_reducible] def modelPatches (c : X → Patch X E) : Model X E where
  coord x := (c x).forward
  fromCoords x _ := (c x).inverse
  mark x y := open Classical in if y ∈ (c x).source then y else x

namespace modelPatches
variable {c : X → Patch X E} (hm : ∀ x, x ∈ (c x).source)
include hm

theorem src (x : X) :
    letI := modelPatches c
    chartSource x = (c x).source := by
  classical
  ext y
  change ((if y ∈ (c x).source then y else x) = y) ↔ _
  split
  · exact iff_of_true rfl ‹_›
  · exact ⟨by rintro rfl; exact hm _, fun hy ↦ False.elim (‹y ∉ (c x).source› hy)⟩

variable [Unparameterized X]

theorem tgt (x : X) :
    letI := modelPatches c
    leafTarget x = (c x).tgt := by
  let := modelPatches c
  change leafTarget x = _
  rw [leafTarget, inter_eq_left.mpr (show chartSource x ⊆ leafSet x from fun _ _ ↦ Unparameterized.leaf _ _), src hm]
  rfl

variable [NormedAddCommGroup E]

theorem inside_iff (x : X) :
    letI := modelPatches c
    Inside x ↔ (c x).tgt ∈ 𝓝 ((c x).forward x) := by
  let := modelPatches c
  change Inside x ↔ _
  rw [Inside, tgt hm]
  rfl

theorem reg [NormedSpace ℝ E] (hr : ∀ x, (c x).Regular) (hs : ∀ x, (c x).Compatible n) :
    letI := modelPatches c
    RegularModel X n := by
  let := modelPatches c
  have he (x y : X) : coord x '' (chartSource x ∩ leafSet y) = (c x).tgt := by
    rw [inter_eq_left.mpr (show chartSource x ⊆ leafSet y from fun _ _ ↦ Unparameterized.leaf _ _), src hm]
    rfl
  exact {
    mem x := by rw [src hm]; exact hm x
    isOpen x := by rw [src hm]; exact (hr x).isOpen
    leftInv x := by rw [src hm]; exact (hr x).left
    smoothOn_coord x := by rw [src hm]; exact (hs x).smoothOn_forward
    smoothOn_chartInverse x := by
      rw [chartImage, src hm]
      refine (hs x).smoothOn_inverse.comp smooth_snd.smoothOn ?_
      rintro _ ⟨z, hz, rfl⟩
      exact (c x).maps_forward hz
    uniqueDiff x y := by rw [he]; exact (hr x).uniqueDiff
    denseInterior x y := by rw [he]; exact (hr x).denseInterior
  }

end modelPatches
end

/-! ## Refining charts by postcomposition -/

namespace Patch
section

variable {X Y Z W : Type*} [TopologicalSpace Y] [Space Y] [TopologicalSpace Z]
  [Space Z] [TopologicalSpace W] [Space W]
  {p : Patch X Y} {q : Patch X Z}

theorem Fits.trans_left {r : Patch Y W} (h : p.Fits n q) (hr : r.Compatible n) :
    (p.trans r).Fits n q := by
  unfold Fits at *
  refine h.comp (hr.smoothOn_inverse.mono ?_) ?_
  · rintro w ⟨hw, -⟩
    rw [tgt_trans] at hw
    exact image_mono inter_subset_right hw
  · rintro w ⟨hw, hw'⟩
    refine ⟨?_, hw'⟩
    rw [tgt_trans] at hw
    obtain ⟨y, ⟨hy, hy'⟩, rfl⟩ := hw
    rwa [hr.left hy']

theorem Fits.trans_right {r : Patch Z W} (h : p.Fits n q) (hr : r.Compatible n) :
    p.Fits n (q.trans r) := by
  unfold Fits at *
  exact hr.smoothOn_forward.comp (h.mono (fun _ hy ↦ ⟨hy.1, hy.2.1⟩)) (fun _ hy ↦ hy.2.2)

end

section
variable {X Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : Patch X Y} {r : Patch Y F}

omit [TopologicalSpace X] [NormedSpace ℝ F] in
/-- The refined target is relatively open when the original target is open. -/
theorem Topological.trans_mem (hr : r.Topological) (ht : IsOpen p.tgt) {z : F}
    (hz : z ∈ (p.trans r).tgt) :
    (p.trans r).tgt ∈ 𝓝[r.tgt] z := by
  rw [tgt_trans] at *
  obtain ⟨y, ⟨hy, hy'⟩, rfl⟩ := hz
  rw [← hr.map_nhds hy']
  exact image_mem_map (inter_mem (ht.mem_nhds hy) (hr.isOpen.mem_nhds hy'))

theorem Topological.regular_trans (hp : p.Topological) (ht : IsOpen p.tgt) (hr : r.Regular) :
    (p.trans r).Regular := by
  have he : (p.trans r).tgt ⊆ r.tgt := by
    rw [tgt_trans]
    exact image_mono inter_subset_right
  refine ⟨hp.trans hr.toTopological, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact (hr.uniqueDiff z (he hz)).mono_nhds (nhdsWithin_le_of_mem (hr.trans_mem ht hz))
  · obtain ⟨u, hu, huz, hus⟩ := mem_nhdsWithin.mp (hr.trans_mem ht hz)
    refine closure_mono (s := u ∩ interior r.tgt) ?_ ?_
    · exact interior_maximal (subset_trans (inter_subset_inter_right u interior_subset) hus)
        (hu.inter isOpen_interior)
    · exact hu.inter_closure ⟨huz, hr.denseInterior (he hz)⟩

end
end Patch

/-! ## Patches of a model -/

section
variable {M F : Type*} [TopologicalSpace M] [Space M] [Model M F]

def coordPatch (x : M) : Patch M F := ⟨chartSource x, coord x, inverseCoord x⟩

variable [Unparameterized M]

theorem tgt_coordPatch (x : M) : (coordPatch x).tgt = leafTarget x := by
  rw [leafTarget, inter_eq_left.mpr (show chartSource x ⊆ leafSet x from fun _ _ ↦ Unparameterized.leaf _ _)]
  rfl

variable [NormedAddCommGroup F] [NormedSpace ℝ F] (n) [RegularModel M n]

theorem ok_coordPatch (x : M) : (coordPatch x).Compatible n := by
  have hb : SmoothOn n (inverseCoord x) (coordPatch x).tgt := by
    refine (RegularModel.smoothOn_chartInverse x).comp
      (smooth_const (Y := Param (Space.parameters M)) (y := Space.parameter x) |>.prodMk smooth_id |>.smoothOn) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy, Prod.ext (Unparameterized.leaf y x) rfl⟩
  refine ⟨⟨RegularModel.isOpen n x, ?_, (RegularModel.smoothOn_coord (n := n) x).continuousOn, hb.continuousOn⟩,
    RegularModel.smoothOn_coord x, hb⟩
  intro y hy
  change chartInverse x (Space.parameter x, coord x y) = y
  rw [show Space.parameter x = Space.parameter y from Unparameterized.leaf x y]
  exact RegularModel.leftInv n x hy

include n in
theorem regular_coordPatch (x : M) : (coordPatch x).Regular :=
  ⟨(ok_coordPatch n x).toTopological, by rw [tgt_coordPatch]; exact RegularModel.uniqueDiff n x x,
    by rw [tgt_coordPatch]; exact RegularModel.denseInterior n x x⟩

end

/-! ## The space and model associated to an atlas -/

variable {X E : Type u} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type*} [TopologicalSpace Y] [Space Y]

namespace BasedAtlas

variable {c : X → Patch X E} (h : BasedAtlas n c)

/-- Space associated to a based atlas. -/
@[implicit_reducible] def space : Space X where
  ambient := E
  embedding x := (c x).forward
  continuousAt_embedding x := (h.regular x).continuousAt (h.mem x)
  parameters := E
  parameter _ := 0
  continuous_parameter := continuous_const

theorem plain : letI := h.space; Unparameterized X :=
  letI := h.space
  ⟨fun _ _ ↦ rfl⟩

/-- Compatible patches are smooth. -/
theorem ok_of_fits {p : Patch X Y} (hp : p.Topological)
    (h₁ : ∀ x, (c x).Fits n p) (h₂ : ∀ x, p.Fits n (c x)) :
    letI := h.space
    p.Compatible n := by
  let := h.space
  refine ⟨hp, smoothOn_iff.mpr (fun x hx ↦ ?_), smoothOn_iff.mpr (fun y hy ↦ ?_)⟩
  · have hc := h.mem x
    have hm : (c x).forward x ∈ (c x).overlap p :=
      ⟨(c x).maps_forward hc, by change (c x).inverse ((c x).forward x) ∈ p.source; rwa [(h.regular x).left hc]⟩
    have hf := (h₁ x _ hm).fits
    have ht : Tendsto (c x).forward (𝓝[p.source] x) (𝓝[(c x).overlap p] ((c x).forward x)) :=
      ((h.regular x).tendsto hc).mono_left nhdsWithin_le_nhds |>.mono_right
        (nhdsWithin_le_of_mem ((h.regular x).overlap_mem hp hm))
    have he : ∀ᶠ z in 𝓝[p.source] x, (c x).inverse ((c x).forward z) = z :=
      eventually_nhdsWithin_of_eventually_nhds
        (((h.regular x).isOpen.eventually_mem hc).mono (fun _ hz ↦ (h.regular x).left hz))
    refine ⟨hp.continuous_forward _ hx, ?_, ?_⟩
    · obtain ⟨q, hq, hq'⟩ := hf.parameter_map
      refine ⟨q, hq, ?_⟩
      filter_upwards [ht.eventually hq', he] with z hz hez
      rw [Function.comp_apply, hez] at hz
      exact hz
    · intro k hk
      obtain ⟨g, hg, hg'⟩ := hf.chart k hk
      refine ⟨g, hg, ?_⟩
      filter_upwards [ht.eventually hg', he] with z hz hez
      rw [Function.comp_apply, Function.comp_apply, hez, (h.regular x).left hc] at hz
      exact hz
  · let x := p.inverse y
    have hm : y ∈ p.overlap (c x) := ⟨hy, h.mem x⟩
    have hf := (h₂ x y hm).fits.mono_of_mem_nhdsWithin (hp.overlap_mem (h.regular x).toTopological hm)
    exact ⟨hp.continuous_inverse y hy, hf.parameter_map, hf.chart⟩

theorem ok (x : X) :
    letI := h.space
    (c x).Compatible n :=
  h.ok_of_fits (h.regular x).toTopological (fun z ↦ h.fits z x) (h.fits x)

@[implicit_reducible] def model : letI := h.space; Model X E :=
  letI := h.space
  modelPatches c

theorem reg : letI := h.space; letI := h.model; RegularModel X n :=
  letI := h.space
  haveI := h.plain
  modelPatches.reg h.mem h.regular h.ok

theorem src (x : X) : letI := h.space; letI := h.model; chartSource x = (c x).source :=
  letI := h.space
  modelPatches.src h.mem x

theorem tgt (x : X) : letI := h.space; letI := h.model; leafTarget x = (c x).tgt :=
  letI := h.space
  haveI := h.plain
  modelPatches.tgt h.mem x

theorem inside_iff (x : X) :
    letI := h.space; letI := h.model
    Inside x ↔ (c x).tgt ∈ 𝓝 ((c x).forward x) :=
  letI := h.space
  haveI := h.plain
  modelPatches.inside_iff h.mem x

theorem full (ht : ∀ x, (c x).tgt ∈ 𝓝 ((c x).forward x)) :
    letI := h.space; letI := h.model; Boundaryless X :=
  letI := h.space
  letI := h.model
  ⟨fun x ↦ (h.inside_iff x).mpr (ht x)⟩

end BasedAtlas

namespace SmoothAtlas

variable {A : Set (Patch X E)} (h : SmoothAtlas n A)

abbrev space : Space X := h.based.space
theorem plain : letI := h.space; Unparameterized X := h.based.plain
abbrev model : letI := h.space; Model X E := h.based.model
theorem reg : letI := h.space; letI := h.model; RegularModel X n := h.based.reg

theorem ok_of_fits {p : Patch X Y} (hp : p.Topological)
    (h₁ : ∀ q ∈ A, q.Fits n p) (h₂ : ∀ q ∈ A, p.Fits n q) :
    letI := h.space
    p.Compatible n :=
  h.based.ok_of_fits hp (fun x ↦ h₁ _ (h.base_mem x)) (fun x ↦ h₂ _ (h.base_mem x))

theorem ok {p : Patch X E} (hp : p ∈ A) : letI := h.space; p.Compatible n :=
  h.ok_of_fits (h.regular p hp).toTopological (fun q hq ↦ h.fits q hq p hp) (h.fits p hp)

theorem full (ht : ∀ p ∈ A, IsOpen p.tgt) :
    letI := h.space; letI := h.model; Boundaryless X :=
  h.based.full (fun x ↦ (ht _ (h.base_mem x)).mem_nhds ((h.base x).maps_forward (h.based.mem x)))

end SmoothAtlas
end Yamabe.Manifolds

end

end

end OAI
