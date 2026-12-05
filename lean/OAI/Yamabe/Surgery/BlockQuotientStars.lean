module

public import OAI.Yamabe.Surgery.BlockQuotientTopology
public import OAI.Yamabe.Surgery.BlockAssemblyProperties
public import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
public import OAI.Yamabe.Surgery.BlockPoint.SeamStep
public import OAI.Yamabe.Surgery.CornerFans
import OAI.Yamabe.Manifolds.AtlasLocalCharts

namespace OAI

/-!
# Local certificates for the closed block quotient

The stars have:

* one petal in the block interior
* two petals along a single-face seam
* a full developed fan of petals at a corner.

In all cases we check that the face identifications match the petal germs,
that petals locally tile after restricting to the closed blocks, and that
overlaps at a parameter are identified by the face gluings.
-/

@[expose] public section
noncomputable section

open Set Filter Topology TopologicalSpace

namespace Yamabe.Surgery.BlockGluing
open StarGlue Manifolds BlockPoint

def glue : StarGlue BlockPoint where
  K := core
  closedK := isCompact_core.isClosed
  Label := Seam ⊕ Seam
  d := Sum.elim firstFace fun e => secondFace e.dst
  sub := by
    rintro (e | e)
    · exact firstFace_subset_core e
    · exact secondFace_subset_core e.dst
  closed := by
    rintro (e | e)
    · exact (isCompact_firstFace e).isClosed
    · exact (isCompact_secondFace e.dst).isClosed
  f := Sum.elim step stepInv
  reverse := by
    rintro (e | e) x hx
    · exact ⟨.inr e, mapsTo_step e hx, (invLocalDiffeomorphismAt_step hx).left.self_of_nhds⟩
    · exact ⟨.inl e, mapsTo_stepInv e hx, (invLocalDiffeomorphismAt_stepInv hx).left.self_of_nhds⟩

def plus (e : Seam) : glue.Label := Sum.inl e
def minus (e : Seam) : glue.Label := Sum.inr e

theorem smooth : ∀ l, ∀ x ∈ glue.d l, SmoothAt ⊤ (glue.f l) x := by
  rintro (e | e) x hx
  · exact (invLocalDiffeomorphismAt_step hx).smoothAt
  · exact (invLocalDiffeomorphismAt_stepInv hx).smoothAt

theorem rel_iff {x y} : glue.Rel x y ↔ Relation.EqvGen Step x y := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ h ih =>
      refine .trans _ _ _ ih ?_
      rcases h with ⟨(e | e), hx, rfl⟩
      · exact .rel _ _ ⟨e, hx, rfl⟩
      · exact .symm _ _ (.rel _ _ ⟨e, mapsTo_stepInv e hx,
          (invLocalDiffeomorphismAt_stepInv hx).left.self_of_nhds⟩)
  · intro h
    induction h with
    | rel _ _ h =>
      obtain ⟨e, hx, rfl⟩ := h
      exact .single ⟨plus e, hx, rfl⟩
    | refl => exact .refl
    | symm _ _ _ ih => exact glue.rel_symm ih
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem interior_centers {x} (hx : x ∈ interior core) : glue.Centers (x = ·) := by
  apply Centers.singleton hx
  rintro (e | e)
  · exact fun he => (firstFace_subset_frontier e he).2 hx
  · exact fun he => (secondFace_subset_frontier e.dst he).2 hx

/-! ### Single-face seams -/

open Klein (width width_pos)

theorem tile {e x} (hx : x ∈ firstSingle e) :
    ∀ᶠ z in 𝓝 x, (z ∈ core ∨ step e z ∈ core) ∧
      (z ∈ core → step e z ∈ core → z ∈ firstFace e) := by
  rcases hx with ⟨x, ⟨hn, hx⟩, rfl⟩
  have hw : |x.1.1| < width := by rw [hn, abs_zero]; exact width_pos
  apply (localDiffeomorphismAt_firstMap e hw).localHomeomorphismAt.eventually_iff.mpr
  have hy := (seam_mem_interior e hn).2 hx
  filter_upwards [
    (isOpen_lt continuous_fst.fst.abs continuous_const).eventually_mem hw,
    continuous_snd.continuousAt.eventually (isOpen_interior.eventually_mem hx),
    (invLocalDiffeomorphismAt_seam e hn).smoothAt.continuousAt.snd.eventually (isOpen_interior.eventually_mem hy)
  ] with z hz hz₁ hz₂
  have ht : |(seam e z).1.1| < width := by rwa [seam_fst, abs_neg]
  rw [step_firstMap e hz, firstMap_mem_core e hz, secondMap_mem_core e.dst ht, seam_fst,
    neg_nonneg]
  constructor
  · exact (le_total 0 z.1.1).imp (fun h => ⟨h, interior_subset hz₁⟩)
      (fun h => ⟨h, interior_subset hz₂⟩)
  · exact fun h h' => firstMap_mem_firstFace e (le_antisymm h'.1 h.1) h.2

theorem first_centers {e x} (hx : x ∈ firstSingle e) :
    glue.Centers (fun z => x = z ∨ step e x = z) := by
  have hy := mapsTo_step_single e hx
  have hl := invLocalDiffeomorphismAt_step (firstSingle_subset e hx)
  obtain ⟨hxf, hxn⟩ := mem_firstSingle_iff.mp hx
  obtain ⟨hyf, hyn⟩ := mem_secondSingle_iff.mp hy
  refine Centers.pair (l := plus e) (k := minus e) (by intro; contradiction) ?_ ?_
    hl.localDiffeomorphismAt.localHomeomorphismAt hl.left (tile hx)
  · intro i
    refine ⟨?_, by rintro rfl; exact hxf⟩
    rcases i with i|i
    · exact fun hi => congrArg plus (firstFace_unique hi hxf)
    · exact fun hi => (hxn i.dst hi).elim
  · intro i
    refine ⟨?_, by rintro rfl; exact hyf⟩
    rcases i with i|i
    · exact fun hi => (hyn i hi).elim
    · intro hi
      have h : i.dst = e.dst := secondFace_unique hi hyf
      exact congrArg minus (by simpa only [Seam.source_dst] using congrArg Seam.source h)

theorem second_centers {e : Seam} {x} (hx : x ∈ secondSingle e.dst) :
    glue.Centers (fun z => x = z ∨ stepInv e x = z) := by
  have left := (invLocalDiffeomorphismAt_stepInv <| secondSingle_subset e.dst hx).left.self_of_nhds
  have h := first_centers (mapsTo_stepInv_single e hx)
  rw [left] at h
  obtain ⟨s, hs⟩ := h
  exact ⟨s, fun z => (hs z).trans or_comm⟩

/-! ### Corners

Take one developed point with zero momenta, and an entire fan.
Each member of the fan gives our petal map (develop, then sector
coordinates). The fan development theorem says the sectors of
the fan tile the normal plane. Doubled sectors in the exceptional
fan do not identify any centers, since deck is free.
-/

open CornerCoord

variable {x : CornerCoord}

theorem dev_core (hx : x.OnCore) (p : DevelopedSector) : OnCore (p.develop x) :=
  (p.develop_onCore_iff x).2 hx

theorem dev_box (hx : x.OnCore) (p : DevelopedSector) : p.develop x ∈ box width := by
  obtain ⟨h₁, h₂⟩ := dev_core hx p
  simp [box, h₁, h₂, width_pos]

theorem near_box (hx : x.OnCore) :
    ∀ᶠ y in 𝓝 x, ∀ p : DevelopedSector, p.develop y ∈ box width :=
  eventually_all.2 fun p => p.continuous_develop.continuousAt.eventually
    ((isOpen_box _).eventually_mem (dev_box hx p))

theorem developedSector_core {p : DevelopedSector} (h : p.develop x ∈ box width) :
    developedSectorMap p x ∈ core ↔ InQuadrant (p.develop x) :=
  sectorMap_mem_core p.sector h

theorem developedSector_face {p : DevelopedSector} (h : p.develop x ∈ box width)
    (h₁ : (p.develop x).1.1 = 0) (h₂ : 0 ≤ (p.develop x).2.1) :
    developedSectorMap p x ∈ firstFace p.sector.edge :=
  (sectorMap_mem_firstFace p.sector _ h).mpr ⟨rfl, h₁, h₂⟩

theorem center_face (hx : x.OnCore) (p : DevelopedSector) :
    developedSectorMap p x ∈ firstFace p.sector.edge :=
  developedSector_face (dev_box hx p) (dev_core hx p).1 (dev_core hx p).2.ge

theorem center_core (hx : x.OnCore) (p : DevelopedSector) : developedSectorMap p x ∈ core :=
  firstFace_subset_core _ (center_face hx p)

theorem developedSector_compare {y : CornerCoord} {p p' : DevelopedSector} (hx : x.OnCore)
    (hy : y.OnCore)
    (he : developedSectorMap p x = developedSectorMap p' y) : p.sector = p'.sector ∧ p.develop x = p'.develop y :=
  (sectorMap_injective _ _ (dev_box hx p) (dev_box hy p')).mp he

theorem developedSector_lh (hx : x.OnCore) (p : DevelopedSector) : LocalHomeomorphismAt
    (developedSectorMap p) x :=
  let dev : CornerCoord ≃ₜ CornerCoord := {
    toFun := p.develop
    invFun := p.undevelop
    left_inv := p.undevelop_develop
    right_inv := p.develop_undevelop
    continuous_toFun := p.continuous_develop
    continuous_invFun := p.continuous_undevelop }
  LocalHomeomorphismAt.comp (localDiffeomorphismAt_sectorMap p.sector (dev_box hx p)).localHomeomorphismAt (dev.isLocalHomeomorph x)

theorem developedSector_step (hx : x.OnCore) (p : DevelopedSector) :
    step p.sector.edge ∘ developedSectorMap p =ᶠ[𝓝 x] developedSectorMap p.next := by
  have hz := dev_core hx p
  filter_upwards [p.continuous_develop.continuousAt.eventually
    (step_sectorMap p.sector hz.1 (by rw [hz.2, abs_zero]; norm_num [Seam.rotLo]))]
    with y he
  simpa only [Function.comp_apply, developedSectorMap, DevelopedSector.sector_next, DevelopedSector.develop_next] using he

/-- Compatibility with all incident seam generators, in either direction. -/
theorem developedSector_step_all (hx : x.OnCore) (p : DevelopedSector) (l : glue.Label)
    (hl : developedSectorMap p x ∈ glue.d l) :
    ∃ p' : DevelopedSector, p'.fan = p.fan ∧ glue.f l ∘ developedSectorMap p =ᶠ[𝓝 x] developedSectorMap p' := by
  rcases l with e | e
  · obtain rfl : e = p.sector.edge := firstFace_unique hl (center_face hx p)
    exact ⟨p.next, p.fan_next, developedSector_step hx p⟩
  · have hf := developedSector_step hx p.prev
    rw [DevelopedSector.next_prev] at hf
    have hm := mapsTo_step _ (center_face hx p.prev)
    have hc := hf.self_of_nhds
    rw [Function.comp_apply] at hc
    rw [hc] at hm
    have eq : e.dst = p.prev.sector.edge.dst := secondFace_unique hl hm
    obtain rfl : e = p.prev.sector.edge := by
      simpa only [Seam.source_dst] using congrArg Seam.source eq
    refine ⟨p.prev, p.fan_prev, ?_⟩
    exact (hf.symm.fun_comp (stepInv _)).trans ((developedSector_lh hx p.prev).continuousAt.eventually
      (invLocalDiffeomorphismAt_step (center_face hx p.prev)).left)

/-- Overlaps right on the corner are handled by walking around the fan. -/
theorem developedSector_rel_center (hx : x.OnCore) {p p' : DevelopedSector} (hf : p.fan = p'.fan) :
    glue.Rel (developedSectorMap p x) (developedSectorMap p' x) :=
  DevelopedSector.walk (P := fun r => glue.Rel (developedSectorMap p x) (developedSectorMap r x))
    (fun r _ h => h.tail ⟨plus _, center_face hx r, (developedSector_step hx r).self_of_nhds⟩)
    hf rfl .refl

/-- Near the center, any overlap of different petals at y in our developed coordinates lies
on a seam or on the corner itself, and is identified by the gluings. -/
theorem developedSector_rel (hx : x.OnCore) :
    ∀ᶠ y in 𝓝 x, ∀ p p' : DevelopedSector, p.fan = p'.fan → developedSectorMap p y ∈ core →
      developedSectorMap p' y ∈ core → glue.Rel (developedSectorMap p y) (developedSectorMap p' y) := by
  refine eventually_all.2 fun p => eventually_all.2 fun p' => ?_
  filter_upwards [near_box hx, developedSector_step hx p, developedSector_step hx p'] with y hy hs hs'
  rw [developedSector_core (hy p), developedSector_core (hy p')]
  intro hf hp hp'
  rcases DevelopedSector.quadrant_overlap hf hp hp' with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩ | h
  · exact .refl
  · exact .single ⟨plus _, developedSector_face (hy p) h hp.2, hs⟩
  · exact glue.rel_symm (.single ⟨plus _, developedSector_face (hy p') h hp'.2, hs'⟩)
  · exact developedSector_rel_center h hf

def corner (k : Fin 5) (hx : x.OnCore) : glue.Star where
  U := CornerCoord
  t := x
  I := {p : DevelopedSector // p.fan = k}
  h p := developedSectorMap p.1
  lh p := developedSector_lh hx p
  mem p := center_core hx p
  injective := by
    intro p p' h
    obtain ⟨hs, he⟩ := developedSector_compare hx hx h
    exact Subtype.ext (DevelopedSector.sector_injective hs he)
  step p l hl := by
    obtain ⟨p', hf, h⟩ := developedSector_step_all hx p l hl
    exact ⟨⟨p', hf.trans p.2⟩, h⟩
  cover := by
    filter_upwards [near_box hx] with y hy
    obtain ⟨p, hp, h⟩ := DevelopedSector.exists_quadrant k y
    exact ⟨⟨p, hp⟩, (developedSector_core (hy p)).2 h⟩
  unique := (developedSector_rel hx).mono fun _ h p p' => h p p' (p.2.trans p'.2.symm)

theorem develop_surjective (hx : x.OnCore) (s : Sector) :
    ∃ y : CornerCoord, y.OnCore ∧ (DevelopedSector.base s).develop y = x :=
  ⟨_, ((DevelopedSector.base s).develop_onCore_iff _).1
    (by rw [DevelopedSector.develop_undevelop]; exact hx), (DevelopedSector.base s).develop_undevelop x⟩

/-- Every closed-block point now has a certificate. -/
theorem full : glue.Full := by
  intro z hz
  rcases core_cases hz with h | ⟨e, h⟩ | ⟨e, h⟩ | ⟨s, x, hx, rfl⟩
  · exact (interior_centers h).hasStar rfl
  · exact (first_centers h).hasStar (Or.inl rfl)
  · rw [← e.dst_source] at h
    exact (second_centers h).hasStar (Or.inl rfl)
  · obtain ⟨y, hy, rfl⟩ := develop_surjective hx s
    exact ⟨corner s.fan hy, ⟨DevelopedSector.base s, rfl⟩, rfl⟩

/-! ### Consequences for the corner charts -/

variable {q : BlockPoint → glue.M} (g : QuotientConditions q)
include g

theorem developedSector_germ {p p' : DevelopedSector} (h : p.fan = p'.fan) {x : CornerCoord}
    (hx : x.OnCore) :
    q ∘ developedSectorMap p =ᶠ[𝓝 x] q ∘ developedSectorMap p' :=
  g.developedSector (corner p'.fan hx) ⟨p, h⟩ ⟨p', rfl⟩

theorem developedSector_germ_fiber (p : DevelopedSector) {x : CornerCoord} (hx : x.OnCore) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ core, q (developedSectorMap p y) = q z ↔
      ∃ p' : DevelopedSector, p'.fan = p.fan ∧ developedSectorMap p' y = z := by
  filter_upwards [g.fiber (corner p.fan hx)] with y hy z hz
  rw [g.eq_proj hz]
  refine eq_comm.trans ((hy ⟨p, rfl⟩ ⟨z, hz⟩).trans ?_)
  exact ⟨fun ⟨p', h⟩ => ⟨p'.1, p'.2, h⟩, fun ⟨p', hf, h⟩ => ⟨⟨p', hf⟩, h⟩⟩

theorem developedSector_eq (p : DevelopedSector) {x : CornerCoord} (hx : x.OnCore) {z}
    (hz : z ∈ core) :
    q (developedSectorMap p x) = q z ↔ ∃ p' : DevelopedSector, p'.fan = p.fan ∧ developedSectorMap p' x = z :=
  (developedSector_germ_fiber g p hx).self_of_nhds z hz

theorem sector_eq_iff {p p' : DevelopedSector} {x y : CornerCoord}
    (hx : x.OnCore) (hy : y.OnCore) :
    q (developedSectorMap p x) = q (developedSectorMap p' y) ↔
      p.fan = p'.fan ∧ (x = y ∨ p.fan = 4 ∧ x = y.deck) := by
  rw [developedSector_eq g p hx (center_core hy p')]
  constructor
  · rintro ⟨r, hf, h⟩
    obtain ⟨hs, he⟩ := developedSector_compare hx hy h
    refine ⟨hf.symm.trans (congrArg Sector.fan hs), ?_⟩
    rcases (DevelopedSector.sector_develop_eq_iff hs x y).mp he with ⟨_, h⟩ | ⟨hne, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨hf.symm.trans (((DevelopedSector.develop_same_sector hs).resolve_left hne).1), h⟩
  · rintro ⟨hf, rfl | ⟨h4, rfl⟩⟩
    · exact ⟨p', hf.symm, rfl⟩
    · refine ⟨p'.opposite, p'.fan_opposite.trans hf.symm, ?_⟩
      simp only [developedSectorMap, DevelopedSector.sector_opposite, DevelopedSector.develop_opposite (hf.symm.trans h4),
        deck_deck]

theorem sector_fan {s t : Sector} {x y : CornerCoord}
    (hx : x.OnCore) (hy : y.OnCore)
    (e : q (sectorMap s x) = q (sectorMap t y)) : s.fan = t.fan := by
  obtain ⟨u, hu, rfl⟩ := develop_surjective hx s
  obtain ⟨v, hv, rfl⟩ := develop_surjective hy t
  exact ((sector_eq_iff g (p := .base s) (p' := .base t) hu hv).mp e).1

theorem sector_injective {s : Sector} (hs : s.fan ≠ 4) {x y : CornerCoord}
    (hx : x.OnCore) (hy : y.OnCore)
    (e : q (sectorMap s x) = q (sectorMap s y)) : x = y := by
  obtain ⟨u, hu, rfl⟩ := develop_surjective hx s
  obtain ⟨v, hv, rfl⟩ := develop_surjective hy s
  have h := ((sector_eq_iff g (p := .base s) (p' := .base s) hu hv).mp e).2
  rw [h.resolve_right (fun h => hs h.1)]

theorem sector_zero {s t : Sector} (h : s.fan = t.fan) :
    q (sectorMap s 0) = q (sectorMap t 0) := by
  simpa only [Function.comp_apply, developedSectorMap, DevelopedSector.sector_base, DevelopedSector.develop_base_zero] using
    (developedSector_germ g (p := .base s) (p' := .base t) h (x := 0) ⟨rfl, rfl⟩).self_of_nhds

end Yamabe.Surgery.BlockGluing

end

end

end OAI
