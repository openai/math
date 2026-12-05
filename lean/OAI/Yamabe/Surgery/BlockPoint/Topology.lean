module

public import OAI.Yamabe.Surgery.BlockPoint.PantsProducts
public import OAI.Yamabe.Surgery.Pants.CollarTopology
public import OAI.Yamabe.Surgery.CornerCoord.Box

namespace OAI

/-!
# Coordinate charts and boundary decomposition of the blocks

See `Yamabe.Surgery.BlockPoint.PantsProducts` for notation.
-/

set_option autoImplicit false

public section
noncomputable section

namespace Yamabe.Surgery.BlockPoint

open Set Filter Topology
open Klein (width)

private theorem width_of_zero {a : ℝ} (h : a = 0) : |a| < width := by
  norm_num [h, width]

instance : T2Space BlockPoint := homeomorph.symm.t2Space

instance : SecondCountableTopology BlockPoint := homeomorph.secondCountableTopology

instance : LocallyCompactSpace BlockPoint := homeomorph.isOpenEmbedding.locallyCompactSpace

theorem isCompact_core : IsCompact core := by
  rw [show core = homeomorph ⁻¹' (univ ×ˢ (Pants.core ×ˢ Pants.core)) by
        ext z; simp [homeomorph_apply, mem_core],
      homeomorph.isCompact_preimage]
  exact isCompact_univ.prod (Pants.isCompact_core.prod Pants.isCompact_core)

theorem isClosed_core : IsClosed core := isCompact_core.isClosed

theorem closure_interior : closure (interior core) = core := by
  rw [show interior core = coordinates ⁻¹' (interior Pants.core ×ˢ interior Pants.core)
       from Set.ext fun _ => mem_interior,
      ← isOpenMap_coordinates.preimage_closure_eq_closure_preimage continuous_coordinates, closure_prod_eq,
      Pants.closure_interior_core, core]

/-! ### The first-factor faces -/

section
variable (e j : Seam) {x : CollarProduct}

theorem firstGet_firstMap (hx : |x.1.1| < width) :
    firstGet e (firstMap e x) = x :=
  Prod.ext (Pants.inverseCollar_cuff e.cuff hx) rfl

theorem firstMap_injective {y : CollarProduct} (hx : |x.1.1| < width) (hy : |y.1.1| < width) :
    firstMap e x = firstMap j y ↔ e = j ∧ x = y := by
  constructor
  · intro h
    obtain ⟨he, hx⟩ := (Pants.cuff_injective e.cuff j.cuff hx hy).mp
      (congrArg (fun z => z.coordinates.1) h)
    exact ⟨Seam.ext (congrArg block h) he, Prod.ext hx (congrArg (fun z => z.coordinates.2) h)⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem firstMap_mem_core (hx : |x.1.1| < width) :
    firstMap e x ∈ core ↔ 0 ≤ x.1.1 ∧ x.2 ∈ Pants.core := by
  rw [mem_core]
  exact and_congr (Pants.cuff_core e.cuff hx) Iff.rfl

theorem firstMap_mem_interior (hx : |x.1.1| < width) :
    firstMap e x ∈ interior core ↔ 0 < x.1.1 ∧ x.2 ∈ interior Pants.core := by
  rw [mem_interior]
  exact and_congr (Pants.cuff_interior e.cuff hx) Iff.rfl

theorem firstMap_mem_firstFace_iff (hx : |x.1.1| < width) :
    firstMap e x ∈ firstFace j ↔ e = j ∧ x.1.1 = 0 ∧ x.2 ∈ Pants.core := by
  constructor
  · rintro ⟨y, ⟨hy, hc⟩, h⟩
    obtain ⟨rfl, rfl⟩ := (firstMap_injective e j hx (width_of_zero hy)).mp h.symm
    exact ⟨rfl, hy, hc⟩
  · rintro ⟨rfl, h, c⟩
    exact firstMap_mem_firstFace e h c

theorem firstMap_mem_firstSingle_iff (hx : |x.1.1| < width) :
    firstMap e x ∈ firstSingle j ↔ e = j ∧ x.1.1 = 0 ∧ x.2 ∈ interior Pants.core := by
  constructor
  · rintro ⟨y, ⟨hy, hc⟩, h⟩
    obtain ⟨rfl, rfl⟩ := (firstMap_injective e j hx (width_of_zero hy)).mp h.symm
    exact ⟨rfl, hy, hc⟩
  · rintro ⟨rfl, h, c⟩
    exact firstMap_mem_firstSingle e h c

theorem firstFace_subset_core : firstFace e ⊆ core := by
  rintro _ ⟨x, ⟨hx, hc⟩, rfl⟩
  exact (firstMap_mem_core e (width_of_zero hx)).mpr ⟨hx.ge, hc⟩

theorem firstFace_subset_frontier : firstFace e ⊆ frontier core := by
  rw [isClosed_core.frontier_eq]
  intro z hz
  refine ⟨firstFace_subset_core e hz, ?_⟩
  obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hz
  rw [firstMap_mem_interior e (width_of_zero hx), hx]
  simp

theorem firstFace_unique {e j : Seam} {z : BlockPoint} (he : z ∈ firstFace e)
    (hj : z ∈ firstFace j) : e = j := by
  obtain ⟨x, ⟨hx, _⟩, rfl⟩ := he
  exact ((firstMap_mem_firstFace_iff e j (width_of_zero hx)).mp hj).1

theorem mem_firstFace {z : BlockPoint} :
    z ∈ firstFace e ↔
      z ∈ core ∧ z.block = e.block ∧ Pants.depth e.cuff z.coordinates.1 = 0 := by
  constructor
  · intro h
    refine ⟨firstFace_subset_core e h, ?_⟩
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := h
    exact ⟨rfl, (Pants.depth_cuff e.cuff (width_of_zero hx)).trans hx⟩
  · rintro ⟨hc, he, h0⟩
    have hb : z.coordinates.1 ∈ Pants.band e.cuff := by
      show Pants.depth e.cuff z.coordinates.1 < width
      rw [h0]; norm_num [width]
    refine ⟨(Pants.inverseCollar e.cuff z.coordinates.1, z.coordinates.2), ⟨?_, (mem_core.mp hc).2⟩, ?_⟩
    · exact (Pants.inverseCollar_fst _ _ hb).trans h0
    · exact BlockPoint.ext he.symm
        (Prod.ext (Pants.cuff_inverseCollar _ _ hb) rfl)

theorem isClosed_firstFace : IsClosed (firstFace e) := by
  have : firstFace e = core ∩
      ({z | z.block = e.block} ∩ {z | Pants.depth e.cuff z.coordinates.1 = 0}) :=
    Set.ext fun _ => mem_firstFace e
  rw [this]
  exact isClosed_core.inter ((isClosed_eq continuous_block continuous_const).inter
    (isClosed_eq ((Pants.continuous_depth _).comp continuous_coordinates.fst) continuous_const))

theorem isCompact_firstFace : IsCompact (firstFace e) :=
  isCompact_core.of_isClosed_subset (isClosed_firstFace e) (firstFace_subset_core e)

end

/-! ### The second-factor faces -/

section
variable (e j : Seam) {x : CollarProduct}

theorem secondGet_secondMap (hx : |x.1.1| < width) :
    secondGet e (secondMap e x) = x :=
  Prod.ext (Pants.inverseCollar_cuff e.cuff hx) rfl

theorem secondMap_injective {y : CollarProduct} (hx : |x.1.1| < width) (hy : |y.1.1| < width) :
    secondMap e x = secondMap j y ↔ e = j ∧ x = y := by
  constructor
  · intro h
    obtain ⟨he, hx⟩ := (Pants.cuff_injective e.cuff j.cuff hx hy).mp
      (congrArg (fun z => z.coordinates.2) h)
    exact ⟨Seam.ext (congrArg block h) he, Prod.ext hx (congrArg (fun z => z.coordinates.1) h)⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem secondMap_mem_core (hx : |x.1.1| < width) :
    secondMap e x ∈ core ↔ 0 ≤ x.1.1 ∧ x.2 ∈ Pants.core := by
  rw [mem_core, and_comm]
  exact and_congr (Pants.cuff_core e.cuff hx) Iff.rfl

theorem secondMap_mem_interior (hx : |x.1.1| < width) :
    secondMap e x ∈ interior core ↔ 0 < x.1.1 ∧ x.2 ∈ interior Pants.core := by
  rw [mem_interior, and_comm]
  exact and_congr (Pants.cuff_interior e.cuff hx) Iff.rfl

theorem secondMap_mem_secondFace_iff (hx : |x.1.1| < width) :
    secondMap e x ∈ secondFace j ↔ e = j ∧ x.1.1 = 0 ∧ x.2 ∈ Pants.core := by
  constructor
  · rintro ⟨y, ⟨hy, hc⟩, h⟩
    obtain ⟨rfl, rfl⟩ := (secondMap_injective e j hx (width_of_zero hy)).mp h.symm
    exact ⟨rfl, hy, hc⟩
  · rintro ⟨rfl, h, c⟩
    exact secondMap_mem_secondFace e h c

theorem secondMap_mem_secondSingle_iff (hx : |x.1.1| < width) :
    secondMap e x ∈ secondSingle j ↔ e = j ∧ x.1.1 = 0 ∧ x.2 ∈ interior Pants.core := by
  constructor
  · rintro ⟨y, ⟨hy, hc⟩, h⟩
    obtain ⟨rfl, rfl⟩ := (secondMap_injective e j hx (width_of_zero hy)).mp h.symm
    exact ⟨rfl, hy, hc⟩
  · rintro ⟨rfl, h, c⟩
    exact secondMap_mem_secondSingle e h c

theorem secondFace_subset_core : secondFace e ⊆ core := by
  rintro _ ⟨x, ⟨hx, hc⟩, rfl⟩
  exact (secondMap_mem_core e (width_of_zero hx)).mpr ⟨hx.ge, hc⟩

theorem secondFace_subset_frontier : secondFace e ⊆ frontier core := by
  rw [isClosed_core.frontier_eq]
  intro z hz
  refine ⟨secondFace_subset_core e hz, ?_⟩
  obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hz
  rw [secondMap_mem_interior e (width_of_zero hx), hx]
  simp

theorem secondFace_unique {e j : Seam} {z : BlockPoint} (he : z ∈ secondFace e)
    (hj : z ∈ secondFace j) : e = j := by
  obtain ⟨x, ⟨hx, _⟩, rfl⟩ := he
  exact ((secondMap_mem_secondFace_iff e j (width_of_zero hx)).mp hj).1

theorem mem_secondFace {z : BlockPoint} :
    z ∈ secondFace e ↔
      z ∈ core ∧ z.block = e.block ∧ Pants.depth e.cuff z.coordinates.2 = 0 := by
  constructor
  · intro h
    refine ⟨secondFace_subset_core e h, ?_⟩
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := h
    exact ⟨rfl, (Pants.depth_cuff e.cuff (width_of_zero hx)).trans hx⟩
  · rintro ⟨hc, he, h0⟩
    have hb : z.coordinates.2 ∈ Pants.band e.cuff := by
      show Pants.depth e.cuff z.coordinates.2 < width
      rw [h0]; norm_num [width]
    refine ⟨(Pants.inverseCollar e.cuff z.coordinates.2, z.coordinates.1), ⟨?_, (mem_core.mp hc).1⟩, ?_⟩
    · exact (Pants.inverseCollar_fst _ _ hb).trans h0
    · exact BlockPoint.ext he.symm
        (Prod.ext rfl (Pants.cuff_inverseCollar _ _ hb))

theorem isClosed_secondFace : IsClosed (secondFace e) := by
  have : secondFace e = core ∩
      ({z | z.block = e.block} ∩ {z | Pants.depth e.cuff z.coordinates.2 = 0}) :=
    Set.ext fun _ => mem_secondFace e
  rw [this]
  exact isClosed_core.inter ((isClosed_eq continuous_block continuous_const).inter
    (isClosed_eq ((Pants.continuous_depth _).comp continuous_coordinates.snd) continuous_const))

theorem isCompact_secondFace : IsCompact (secondFace e) :=
  isCompact_core.of_isClosed_subset (isClosed_secondFace e) (secondFace_subset_core e)

end

/-! ### Sector charts -/

section
variable (s : Sector) (j : Seam) {x : CornerCoord}

theorem sectorMap_eq_firstMap (x : CornerCoord) :
    sectorMap s x = firstMap s.edge (x.1, Pants.cuff s.cuff x.2) := rfl

theorem sectorMap_eq_secondMap (x : CornerCoord) :
    sectorMap s x = secondMap s.second (x.2, Pants.cuff s.edge.cuff x.1) := rfl

theorem sectorGet_sectorMap (hx : x ∈ CornerCoord.box width) :
    sectorGet s (sectorMap s x) = x :=
  Prod.ext (Pants.inverseCollar_cuff s.edge.cuff hx.1) (Pants.inverseCollar_cuff s.cuff hx.2)

theorem sectorMap_injective (t : Sector) {y : CornerCoord} (hx : x ∈ CornerCoord.box width)
    (hy : y ∈ CornerCoord.box width) :
    sectorMap s x = sectorMap t y ↔ s = t ∧ x = y := by
  constructor
  · rw [sectorMap_eq_firstMap, sectorMap_eq_firstMap, firstMap_injective _ _ hx.1 hy.1,
        Prod.mk.injEq, Pants.cuff_injective _ _ hx.2 hy.2]
    rintro ⟨he, hx, hc, hy⟩
    exact ⟨Sector.ext he hc, Prod.ext hx hy⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem sectorMap_mem_core (hx : x ∈ CornerCoord.box width) :
    sectorMap s x ∈ core ↔ x.InQuadrant := by
  rw [sectorMap_eq_firstMap, firstMap_mem_core _ hx.1, Pants.cuff_core _ hx.2]
  rfl

theorem sectorMap_mem_interior (hx : x ∈ CornerCoord.box width) :
    sectorMap s x ∈ interior core ↔ 0 < x.1.1 ∧ 0 < x.2.1 := by
  rw [sectorMap_eq_firstMap, firstMap_mem_interior _ hx.1, Pants.cuff_interior _ hx.2]

theorem sectorMap_mem_firstFace (hx : x ∈ CornerCoord.box width) :
    sectorMap s x ∈ firstFace j ↔ s.edge = j ∧ x.1.1 = 0 ∧ 0 ≤ x.2.1 := by
  rw [sectorMap_eq_firstMap, firstMap_mem_firstFace_iff _ _ hx.1, Pants.cuff_core _ hx.2]

theorem sectorMap_mem_secondFace (hx : x ∈ CornerCoord.box width) :
    sectorMap s x ∈ secondFace j ↔ s.second = j ∧ x.2.1 = 0 ∧ 0 ≤ x.1.1 := by
  rw [sectorMap_eq_secondMap, secondMap_mem_secondFace_iff _ _ hx.2, Pants.cuff_core _ hx.1]

theorem sectorMap_mem_firstSingle (hx : x ∈ CornerCoord.box width) :
    sectorMap s x ∈ firstSingle j ↔ s.edge = j ∧ x.1.1 = 0 ∧ 0 < x.2.1 := by
  rw [sectorMap_eq_firstMap, firstMap_mem_firstSingle_iff _ _ hx.1, Pants.cuff_interior _ hx.2]

theorem sectorMap_mem_secondSingle (hx : x ∈ CornerCoord.box width) :
    sectorMap s x ∈ secondSingle j ↔ s.second = j ∧ x.2.1 = 0 ∧ 0 < x.1.1 := by
  rw [sectorMap_eq_secondMap, secondMap_mem_secondSingle_iff _ _ hx.2, Pants.cuff_interior _ hx.1]

theorem sectorMap_onCore (hx : x.OnCore) :
    sectorMap s x ∈ firstFace s.edge ∧ sectorMap s x ∈ secondFace s.second := by
  have h : x ∈ CornerCoord.box width := ⟨width_of_zero hx.1, width_of_zero hx.2⟩
  exact ⟨(sectorMap_mem_firstFace s _ h).mpr ⟨rfl, hx.1, hx.2.ge⟩,
         (sectorMap_mem_secondFace s _ h).mpr ⟨rfl, hx.2, hx.1.ge⟩⟩

end

/-! ### Classification -/

private theorem cases_pants {y : Pants} (hy : y ∈ Pants.core) :
    y ∈ interior Pants.core ∨ ∃ i a, y = Pants.cuff i (0, a) := by
  by_cases h : y ∈ interior Pants.core
  · exact .inl h
  · right
    rw [← Pants.frontier_iff_cuff, Pants.isClosed_core.frontier_eq]
    exact ⟨hy, h⟩

/-- Four mutually exclusive strata. -/
theorem core_cases {z : BlockPoint} (hz : z ∈ core) :
    z ∈ interior core ∨
    (∃ e, z ∈ firstSingle e) ∨
    (∃ e, z ∈ secondSingle e) ∨
    (∃ (s : Sector) (x : CornerCoord), x.OnCore ∧ z = sectorMap s x) := by
  obtain ⟨tag, y, w⟩ := z
  obtain ⟨hy, hw⟩ := mem_core.mp hz
  change y ∈ _ at hy
  change w ∈ _ at hw

  rcases cases_pants hy with h | ⟨i, a, rfl⟩
  · rcases cases_pants hw with g | ⟨j, b, rfl⟩
    · left; exact mem_interior.mpr ⟨h, g⟩
    · right; right; left
      exact ⟨⟨tag, j⟩, ((0, b), y), ⟨rfl, h⟩, rfl⟩
  · rcases cases_pants hw with g | ⟨j, b, rfl⟩
    · right; left
      exact ⟨⟨tag, i⟩, ((0, a), w), ⟨rfl, g⟩, rfl⟩
    · right; right; right
      exact ⟨⟨⟨tag, i⟩, j⟩, ((0, a), (0, b)), ⟨rfl, rfl⟩, rfl⟩

theorem mem_frontier {z : BlockPoint} :
    z ∈ frontier core ↔ (∃ e, z ∈ firstFace e) ∨ ∃ e, z ∈ secondFace e := by
  constructor
  · intro h
    rw [isClosed_core.frontier_eq] at h
    rcases core_cases h.1 with hz | ⟨e, he⟩ | ⟨e, he⟩ | ⟨s, x, hx, rfl⟩
    · exact (h.2 hz).elim
    · exact .inl ⟨e, firstSingle_subset e he⟩
    · exact .inr ⟨e, secondSingle_subset e he⟩
    · exact .inl ⟨s.edge, (sectorMap_onCore s hx).1⟩
  · rintro (⟨e, h⟩|⟨e, h⟩)
    · exact firstFace_subset_frontier e h
    · exact secondFace_subset_frontier e h

theorem mem_firstSingle_iff {z : BlockPoint} {e : Seam} :
    z ∈ firstSingle e ↔ z ∈ firstFace e ∧ ∀ j, z ∉ secondFace j := by
  constructor
  · intro h
    refine ⟨firstSingle_subset e h, ?_⟩
    obtain ⟨x, ⟨_, hx⟩, rfl⟩ := h
    rintro j ⟨y, ⟨hy, _⟩, h⟩
    have eq : Pants.cuff j.cuff y.1 = x.2 := congrArg (fun z => z.coordinates.2) h
    rw [← eq, Pants.cuff_interior _ (width_of_zero hy), hy] at hx
    exact lt_irrefl _ hx
  · rintro ⟨he, hn⟩
    obtain ⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩ := he
    change w ∈ _ at hw
    rcases cases_pants hw with hint | ⟨j, b, rfl⟩
    · exact firstMap_mem_firstSingle e ha hint
    · exact (hn _ (sectorMap_onCore ⟨e, j⟩ (x := (a, (0, b))) ⟨ha, rfl⟩).2).elim

theorem mem_secondSingle_iff {z : BlockPoint} {e : Seam} :
    z ∈ secondSingle e ↔ z ∈ secondFace e ∧ ∀ j, z ∉ firstFace j := by
  constructor
  · intro h
    refine ⟨secondSingle_subset e h, ?_⟩
    obtain ⟨x, ⟨_, hx⟩, rfl⟩ := h
    rintro j ⟨y, ⟨hy, _⟩, h⟩
    have eq : Pants.cuff j.cuff y.1 = x.2 := congrArg (fun z => z.coordinates.1) h
    rw [← eq, Pants.cuff_interior _ (width_of_zero hy), hy] at hx
    exact lt_irrefl _ hx
  · rintro ⟨he, hn⟩
    obtain ⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩ := he
    change w ∈ _ at hw
    rcases cases_pants hw with hint | ⟨j, b, rfl⟩
    · exact secondMap_mem_secondSingle e ha hint
    · exact (hn _ (sectorMap_onCore ⟨⟨e.block, j⟩, e.cuff⟩ (x := ((0, b), a)) ⟨rfl, ha⟩).1).elim

end Yamabe.Surgery.BlockPoint

end

end

end OAI
