module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.CrossNear
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.MoveTo
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittDepth
import Mathlib.Topology.Order.OrderClosed

/-!
# Transporting representatives

When the tags change within a shape, we can replace each site with one at
the new tags, matching through any depth through which tags agree. This
needs only the integral contraction argument, not meromorphic motion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open Profile Filter Topology
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F} {s : ℝ}


variable (C) in
lemma eventually_tagsNear_residual :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), C.TagsNear (residual S F) s := by
  apply eventually_all.mpr
  intro i
  obtain ⟨s,hs,h⟩ := (C.tag i).deep
  rw [← Tags.comap_depth, Ideal.mem_comap] at h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hs)] with t ht
  rw [← Tags.comap_depth, Ideal.mem_comap]
  exact F.depth_anti ht h

variable (C C') in
lemma exists_tagsNear : ∃ s > 0, C.TagsNear C' s := by
  obtain ⟨s,hs,h,h'⟩ := ((eventually_mem_nhdsWithin).and
    (C.eventually_tagsNear_residual.and C'.eventually_tagsNear_residual)).exists
  exact ⟨s,hs,h.trans h'.symm⟩

private lemma z_map (h : C.TagsNear C' s) (i) :
    let f := Ideal.Quotient.mk (F.depth s)
    (fun j => Units.map f.toMonoidHom ((C.tags i).z j)) =
      fun j => Units.map f.toMonoidHom ((C'.tags i).z j) := by
  intro f
  funext j
  apply Units.ext
  have hh := h ⟨i,j⟩
  rw [← Tags.comap_depth, Ideal.mem_comap, map_sub] at hh
  exact Ideal.Quotient.eq.mpr hh

private lemma dep (C : Scene S F) (i) : (C.tags i).DepthOK F.depth R.p :=
  Tags.witt_depthOK ..

private lemma trip_congr (h : C.TagsNear C' s) (i) (v) :
    Gauge.Congr (F.depth s) ((C.tags i).trip v) ((C'.tags i).trip v) := by
  rw [Gauge.Congr,Tags.trip,Tags.trip,VertexData.map_trip,VertexData.map_trip,z_map h]


private lemma close (C' : Scene S F) (i) (x : (C.tags i).Framed) :
    ∃ y : (C'.tags i).Framed, x.data = y.data ∧ ∀ s > 0, C.TagsNear C' s →
      Gauge.Congr (F.depth s) x.close y.close := by
  have solve (s) (hs : 0 < s) (h : C.TagsNear C' s) :
      ∃! z, Gauge.Congr (F.depth s) z x.close ∧
        (C'.tags i).F z * (C'.tags i).trip x.data = z :=
    (dep C' i).solve hs _ _ (by
      nth_rw 1 [x.lang]
      exact (Gauge.Congr.refl ..).mul (trip_congr h i x.data))
  obtain ⟨t,ht,k⟩ := C.exists_tagsNear C'
  obtain ⟨z,⟨hz,g⟩,u⟩ := solve t ht k
  refine ⟨⟨x.data,z,g.symm⟩,rfl,fun s hs h => ?_⟩
  rcases le_total s t with le|le
  · exact hz.symm.mono (F.depth_anti le)
  · obtain ⟨w,⟨hw,gw⟩,-⟩ := solve s hs h
    cases u w ⟨hw.mono (F.depth_anti le),gw⟩
    exact hw.symm


/-- Framed transport preserving data and respecting tag-depths. -/
lemma exists_rep_framed (C') (x : C.Framed) :
    ∃ y : Scene.Framed C', (∀ i, (x i).data = (y i).data) ∧
      (∀ i s, 0 < s → C.TagsNear C' s → Gauge.Congr (F.depth s) (x i).close (y i).close) ∧
      ∀ s, C.TagsNear C' s → CrossNear (.const s) x.strings y.strings := by
  choose y e c using fun i => close C' i (x i)
  have near (s) (hs : 0 < s) (h : C.TagsNear C' s) :
      CrossNear (.const s) x.strings (fun i => (y i).string) := by
    constructor
    · intro i j
      rw [Framed.strings,Shape.Depths.const]
      apply Coset.close_mk_of_congr
      rw [Tags.Framed.latFrame,Tags.Framed.latFrame]
      apply Gauge.Congr.mul
      · exact ((dep C i).F_congr hs (c i s hs h)).mono
          (F.depth_anti (le_mul_of_one_le_left hs.le (dep C i).one_lt.le))
      · rw [Gauge.Congr,VertexData.map_travel,VertexData.map_travel,z_map h,e]
    · intro i j
      rw [Framed.strings,Shape.Depths.const]
      apply Coset.close_mk_of_congr
      erw [Tags.Framed.auxFrame,Tags.Framed.auxFrame,Gauge.Congr,
        VertexData.map_move _ (C.tags i).z _ (.inr j),
        VertexData.map_move _ (C'.tags i).z _ (.inr j),z_map h,e]
  refine ⟨y,e,c,fun s h => ?_⟩
  rcases lt_or_ge 0 s with hs|hs
  · exact near s hs h
  · obtain ⟨t,ht,k⟩ := C.exists_tagsNear C'
    exact (near t ht k).mono (Shape.Depths.const_mono (hs.trans ht.le))


lemma exists_rep (C') (u : C.Strings) :
    ∃ v : Scene.Strings C', ∀ s, C.TagsNear C' s → CrossNear (.const s) u v := by
  choose x hx using fun i => Tags.Framed.string_surjective (u i)
  obtain ⟨y,-,-,h⟩ := exists_rep_framed C' x
  exact ⟨y.strings, (show Framed.strings x = u from funext hx) ▸ h⟩

variable (C C') in
def rep (x : C.Strings) : C'.Strings :=
  (exists_rep C' x).choose

lemma TagsNear.rep_cross (h : C.TagsNear C' s) (x : C.Strings) :
    CrossNear (.const s) x (C.rep C' x) :=
  (exists_rep C' x).choose_spec s h

lemma TagsNear.crossNear_iff (h : C.TagsNear C' s) {x : C.Strings} {y : C'.Strings} :
    CrossNear (.const s) x y ↔ C'.Near (.const s) (C.rep C' x) y :=
  ⟨fun k => ((h.rep_cross _).symm.trans k).near,
   fun k => (h.rep_cross _).trans k.crossNear⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
