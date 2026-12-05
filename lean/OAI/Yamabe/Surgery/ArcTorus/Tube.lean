module

public import OAI.Yamabe.Surgery.ArcTorus.TubeData
import OAI.Yamabe.Surgery.ArcTorus.TubeGlue
import OAI.Yamabe.Surgery.ArcTorus.ChartDifferential
import OAI.Yamabe.Surgery.CornerFans
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Manifolds.AtlasLocalCharts

namespace OAI

/-!
# An embedded tube about the arc torus

Away from the endpoints, each half of the torus is embedded in an open
face of the glued blocks. The endpoints belong to distinct ordinary corners
with injective sector charts. Shrinking the tube gives an embedding disjoint
from the exceptional corner. The fibers of `blockMap` determine all lifts
of points in this tube to individual blocks.
-/

noncomputable section

namespace Yamabe.Surgery.ArcTorus.TubeCharts
open Set Filter Topology
open Manifolds BlockPoint
open Klein (width)
open Pants (seamChart cuff)

/-! ## Block quotient strata -/

/-- Open face pieces, indexed by seam. false: second-factor (target).
true: first-factor (source). -/
def Single : Bool → Seam → Set BlockPoint
  | false, e => secondSingle e.dst
  | true, e => firstSingle e

section
variable {b b' : Bool} {e e' : Seam} {x y : BlockPoint}

theorem interior_uniq (hx : x ∈ interior core) (hy : y ∈ core)
    (he : blockMap y = blockMap x) : y = x :=
  ((blockMap_interior hx hy).mp he.symm).symm

def Face : Bool → Seam → Set BlockPoint
  | false, e => secondFace e.dst
  | true, e => firstFace e

theorem single_face (hx : x ∈ Single b e) : x ∈ Face b e := by
  cases b
  · exact secondSingle_subset _ hx
  · exact firstSingle_subset _ hx

theorem single_boundary (hx : x ∈ Single b e) :
    x ∈ core \ interior core := by
  rw [← isClosed_core.frontier_eq]
  cases b
  · exact secondFace_subset_frontier _ (single_face hx)
  · exact firstFace_subset_frontier _ (single_face hx)

theorem eq_of_joinMap_eq (hx : x ∈ Single b e) (hx' : x ∈ Face b' e') :
    b = b' ∧ e = e' := by
  cases b <;> cases b'
  · exact ⟨rfl, by simpa using congrArg Seam.source (secondFace_unique (single_face hx) hx')⟩
  · exact ((mem_secondSingle_iff.mp hx).2 _ hx').elim
  · exact ((mem_firstSingle_iff.mp hx).2 _ hx').elim
  · exact ⟨rfl, firstFace_unique (single_face hx) hx'⟩

private theorem width₀ {x : ℝ} (hx : x = 0) : |x| < width := hx ▸ zero_width

/-- A second lift over an open-face point, when distinct, must be on the
paired face. Use the single-face fiber rule and that step or inverse
step has zero normal momentum at normal momentum zero. This file
needs no additional step lemmas: in this argument the second lift
is already assumed to lie in closed blocks. -/
theorem single_fiber (hx : x ∈ Single b e)
    (hy : y ∈ core) (he : blockMap y = blockMap x) :
    y = x ∨ y ∈ Face (!b) e := by
  cases b
  · rcases (blockMap_secondSingle (e := e) hx hy).mp he.symm with h | h
    · exact Or.inl h.symm
    right
    have h0 : (secondGet e.dst x).1.1 = 0 := by
      obtain ⟨z, ⟨hz, _⟩, rfl⟩ := hx
      rwa [secondGet_secondMap _ (width₀ hz)]
    let z := seamInv e (secondGet e.dst x)
    have hz : z.1.1 = 0 := by
      change -(secondGet e.dst x).1.1 = 0
      rw [h0, neg_zero]
    change firstMap e z = y at h
    rw [← h] at hy ⊢
    exact firstMap_mem_firstFace _ hz ((firstMap_mem_core _ (width₀ hz)).mp hy).2
  · rcases (blockMap_firstSingle (e := e) hx hy).mp he.symm with h | h
    · exact Or.inl h.symm
    right
    have h0 : (firstGet e x).1.1 = 0 := by
      obtain ⟨z, ⟨hz, _⟩, rfl⟩ := hx
      rwa [firstGet_firstMap _ (width₀ hz)]
    let z := seam e (firstGet e x)
    have hz : z.1.1 = 0 := by
      change -(firstGet e x).1.1 = 0
      rw [h0, neg_zero]
    change secondMap e.dst z = y at h
    rw [← h] at hy ⊢
    exact secondMap_mem_secondFace _ hz ((secondMap_mem_core _ (width₀ hz)).mp hy).2

variable {s s' : Sector} {z z' : CornerCoord}

theorem onCore_box (hz : z.OnCore) : z ∈ CornerCoord.box width :=
  axis_subset_tubeDomain width_pos hz

theorem corner_core (s : Sector) (hz : z.OnCore) : sectorMap s z ∈ core :=
  (sectorMap_mem_core s (onCore_box hz)).mpr ⟨hz.1.ge, hz.2.ge⟩

theorem corner_not_interior (s : Sector) (hz : z.OnCore) :
    sectorMap s z ∉ interior core := by
  rw [sectorMap_mem_interior s (onCore_box hz)]
  exact fun h => h.1.ne' hz.1

theorem corner_not_single (s : Sector) (hz : z.OnCore) :
    sectorMap s z ∉ Single b e := by
  cases b
  · intro h
    exact (mem_secondSingle_iff.mp h).2 _ (sectorMap_onCore s hz).1
  · intro h
    exact (mem_firstSingle_iff.mp h).2 _ (sectorMap_onCore s hz).2

end

/-! Consequences -/

section
variable {b b' : Bool} {e e' : Seam} {x y : BlockPoint}

/-- Over a point of blockManifold, all single lifts belong to the same face pair;
specifying the side recovers the lift. -/
theorem q_single (hx : x ∈ Single b e) (hy : y ∈ Single b' e')
    (he : blockMap x = blockMap y) :
    e = e' ∧ (b = b' → x = y) := by
  rcases single_fiber hy (single_boundary hx).1 he with rfl | hx'
  · exact ⟨(eq_of_joinMap_eq hx (single_face hy)).2, fun _ => rfl⟩
  · obtain ⟨h, h'⟩ := eq_of_joinMap_eq hx hx'
    exact ⟨h', fun hb => by rw [hb] at h; cases b' <;> contradiction⟩

theorem q_single_corner (hx : x ∈ Single b e) (s : Sector)
    {z : CornerCoord} (hz : z.OnCore) : blockMap x ≠ blockMap (sectorMap s z) := by
  intro he
  let p := DevelopedSector.base s
  have hz' : (p.undevelop z).OnCore := by
    rw [← DevelopedSector.develop_onCore_iff p, p.develop_undevelop]; exact hz
  have he' : blockMap (developedSectorMap p (p.undevelop z)) = blockMap x := by
    rw [developedSectorMap, p.develop_undevelop]; exact he.symm
  obtain ⟨q, _, rfl⟩ := (blockMap_developedSector p hz' (single_boundary hx).1).mp he'
  exact corner_not_single _ ((q.develop_onCore_iff _).mpr hz') hx

theorem q_triple {z : BlockPoint}
    (hx : x ∈ Single true e) (hy : y ∈ Single false e) (hz : z ∈ core)
    (hzx : blockMap z = blockMap x) (hzy : blockMap z = blockMap y) :
    z = x ∨ z = y := by
  rcases (blockMap_firstSingle (e := e) hx hz).mp hzx.symm with h | h
  · exact Or.inl h.symm
  rcases (blockMap_firstSingle (e := e) hx (single_boundary hy).1).mp
    (hzx.symm.trans hzy) with rfl | h'
  · cases (eq_of_joinMap_eq hx (single_face hy)).1
  · exact Or.inr (h.symm.trans h')

theorem q_single_interior (hx : x ∈ Single b e) (hy : y ∈ interior core) :
    blockMap x ≠ blockMap y := by
  intro he
  exact (single_boundary hx).2 ((interior_uniq hy (single_boundary hx).1 he).symm ▸ hy)

theorem q_corner_interior (s : Sector) {z : CornerCoord} (hz : z.OnCore)
    (hy : y ∈ interior core) : blockMap (sectorMap s z) ≠ blockMap y := by
  intro he
  exact corner_not_interior s hz ((interior_uniq hy (corner_core s hz) he).symm ▸ hy)

end

/-! ## Axis normal forms -/

private abbrev center (s : ℝ) (θ : UnitAddCircle) : ChartDomain := ((0, s), (0, θ))
private abbrev Xseam (b : Bool) : Seam := ⟨b, 0⟩
private abbrev cap (i : Bool) (θ : UnitAddCircle) : CornerCoord :=
  ((0, angle i 0 0), (0, θ))

private theorem cap_core (i : Bool) (θ : UnitAddCircle) : (cap i θ).OnCore := ⟨rfl, rfl⟩

private theorem central_single (b : Bool) (θ : UnitAddCircle) {s : ℝ} (hs : |s| < 1/4) :
    branch b (center s θ) ∈ Single b (Xseam b) := by
  have he : seamChart 0 (0, s) ∈ interior Pants.core :=
    (Pants.seamChart_interior 0 (Pants.mem_seamDomain zero_width hs.le)).mpr hs
  cases b
  · exact ⟨((0, θ), seamChart 0 (0, s)), ⟨rfl, he⟩, rfl⟩
  · exact ⟨((0, θ), seamChart 0 (0, s)), ⟨rfl, he⟩, rfl⟩

private theorem central_agree (b : Bool) (θ : UnitAddCircle) {s : ℝ} (hs : |s| ≤ 1/4) :
    tube (toTubeCoordinates b (center s θ)) = blockMap (branch b (center s θ)) := by
  obtain ⟨r, g⟩ := glue.exists
  have h : |(0:ℝ)| < r := by simpa only [abs_zero] using g.pos
  exact g.formula b h h hs

private theorem central_hub (b : Bool) (θ : UnitAddCircle) {s : ℝ} (hs : |s| ≤ 1/4) :
    blockMap (branch b (center s θ)) ∈ coreTorus :=
  ⟨_, (toTubeCoordinates_axis ..).mpr ⟨rfl, rfl⟩, central_agree b θ hs⟩

private theorem central_injective (b : Bool) {s s' : ℝ} {θ θ' : UnitAddCircle}
    (hs : |s| < 1/4) (hs' : |s'| < 1/4)
    (he : branch b (center s θ) = branch b (center s' θ')) :
    center s θ = center s' θ' := by
  have hp : seamChart 0 (0, s) = seamChart 0 (0, s') ∧ cuff 0 (0, θ) = cuff 0 (0, θ') := by
    have h1 := congrArg (·.coordinates.1) he
    have h2 := congrArg (·.coordinates.2) he
    cases b
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
  exact Prod.ext
    ((Pants.seamChart_injective 0 0 (Pants.mem_seamDomain zero_width hs.le)
      (Pants.mem_seamDomain zero_width hs'.le)).mp hp.1).2
    ((Pants.cuff_injective 0 0 zero_width zero_width).mp hp.2).2

private theorem center_axis (b : Bool) {s p u : ℝ} {θ : UnitAddCircle}
    (hz : toTubeCoordinates b ((p, s), (u, θ)) ∈ axis) : p = 0 ∧ u = 0 :=
  (toTubeCoordinates_axis ..).mp hz

/-- Represent an axis point either by a single lift on the distinguished
side of X seam b, or by the distinguished sector at a tip. -/
private theorem classify_axis {z : Coord} (hz : z ∈ axis) :
    (∃ b s θ, |s| < 1/4 ∧ branch b (center s θ) ∈ Single b (Xseam b) ∧
      z = toTubeCoordinates b (center s θ) ∧ tube z = blockMap (branch b (center s θ))) ∨
    (∃ i θ, z = toTubeCoordinates false (center (edgeEndpoint i) θ) ∧
      tube z = blockMap (sectorMap (join i) (cap i θ))) := by
  rcases pieces z with ⟨b, ⟨⟨p, s⟩, u, θ⟩, rfl, hs⟩ | ⟨i, p, ⟨u, θ⟩, rfl⟩
  · obtain ⟨rfl, rfl⟩ := center_axis b hz
    exact Or.inl ⟨b, s, θ, hs, central_single b θ hs, rfl, central_agree b θ hs.le⟩
  · obtain ⟨rfl, rfl⟩ := center_axis false hz
    right
    obtain ⟨r, g⟩ := glue.exists
    have h : |(0 : ℝ)| < r := by simpa only [abs_zero] using g.pos
    exact ⟨i, θ, rfl, g.tip_formula i h h⟩

theorem interior_not_hub {x : BlockPoint} (hx : x ∈ interior core) :
    blockMap x ∉ coreTorus := by
  rintro ⟨z, hz, he⟩
  rcases classify_axis hz with ⟨_, _, _, _, hy, _, hy'⟩ | ⟨_, _, _, hy'⟩
  · exact q_single_interior hy hx (hy'.symm.trans he)
  · exact q_corner_interior _ (cap_core ..) hx (hy'.symm.trans he)

theorem face_not_hub {e : Seam} (he : e.cuff ≠ 0) {x : BlockPoint} (hx : x ∈ firstSingle e) :
    blockMap x ∉ coreTorus := by
  change x ∈ Single true e at hx
  rintro ⟨z, hz, heq⟩
  rcases classify_axis hz with ⟨_, _, _, _, hy, _, hy'⟩ | ⟨_, _, _, hy'⟩
  · exact he (congrArg Seam.cuff (q_single hx hy (heq.symm.trans hy')).1)
  · exact q_single_corner hx _ (cap_core ..) (heq.symm.trans hy')

private theorem X_unique {b : Bool} {x : BlockPoint} (hx : x ∈ Single b (Xseam b))
    {z : Coord} (hz : z ∈ axis) (he : blockMap x = tube z) :
    ∃ s θ, |s| < 1/4 ∧ z = toTubeCoordinates b (center s θ) ∧ x = branch b (center s θ) := by
  rcases classify_axis hz with ⟨b', s, θ, hs, hy, hzy, hy'⟩ | ⟨_, _, _, hy'⟩
  · obtain ⟨he, he'⟩ := q_single hx hy (he.trans hy')
    have hb : b = b' := congrArg Seam.block he
    subst b'
    exact ⟨s, θ, hs, hzy, he' rfl⟩
  · exact False.elim (q_single_corner hx _ (cap_core ..) (he.trans hy'))

private theorem edge0 {s : ℝ} (hs : |s| < 1/4) : seamChart 0 (0, s) ∈ Pants.edge 0 :=
  (Pants.seamChart_edge 0 0 (Pants.mem_seamDomain zero_width hs.le)).mpr ⟨rfl, rfl⟩

theorem faceA {x : BlockPoint} (hx : x ∈ secondSingle ⟨false, 0⟩) :
    blockMap x ∈ coreTorus ↔ x.coordinates.1 ∈ Pants.edge 0 := by
  constructor
  · change x ∈ Single false (Xseam false) at hx
    rintro ⟨z, hz, he⟩
    obtain ⟨s, θ, hs, _, rfl⟩ := X_unique hx hz he.symm
    exact edge0 hs
  · obtain ⟨⟨⟨u, θ⟩, y⟩, ⟨hu, hy⟩, rfl⟩ := hx
    change u = 0 at hu
    subst u
    intro he
    change y ∈ Pants.edge 0 at he
    obtain ⟨s, hs, rfl⟩ := edge_chart (interior_subset hy) he
    exact central_hub false θ hs

theorem faceB {x : BlockPoint} (hx : x ∈ firstSingle ⟨true, 0⟩) :
    blockMap x ∈ coreTorus ↔ x.coordinates.2 ∈ Pants.edge 0 := by
  constructor
  · change x ∈ Single true (Xseam true) at hx
    rintro ⟨z, hz, he⟩
    obtain ⟨s, θ, hs, _, rfl⟩ := X_unique hx hz he.symm
    exact edge0 hs
  · obtain ⟨⟨⟨u, θ⟩, y⟩, ⟨hu, hy⟩, rfl⟩ := hx
    change u = 0 at hu
    subst u
    intro he
    change y ∈ Pants.edge 0 at he
    obtain ⟨s, hs, rfl⟩ := edge_chart (interior_subset hy) he
    exact central_hub true θ hs

private theorem corner_obs (s : Sector) {w : CornerCoord} (hw : w.OnCore)
    {z : Coord} (hz : z ∈ axis) (he : blockMap (sectorMap s w) = tube z) :
    ∃ i θ, s.fan = (join i).fan ∧ z = toTubeCoordinates false (center (edgeEndpoint i) θ) ∧
      blockMap (sectorMap s w) = blockMap (sectorMap (join i) (cap i θ)) := by
  rcases classify_axis hz with ⟨_, _, _, _, hy, _, hy'⟩ | ⟨i, θ, hzy, hy'⟩
  · exact False.elim (q_single_corner hy s hw (he.trans hy').symm)
  · exact ⟨i, θ, blockMap_sector_fan hw (cap_core ..) (he.trans hy'), hzy, he.trans hy'⟩

theorem sector_zero (s : Sector) : blockMap (sectorMap s 0) ∉ coreTorus := by
  have hc : (0 : CornerCoord).OnCore := ⟨rfl, rfl⟩
  rintro ⟨z, hz, he⟩
  obtain ⟨i, θ, hf, _, he⟩ := corner_obs s hc hz he.symm
  have hi := join_nonexc i
  have he' := (blockMap_sector_zero hf.symm).trans he
  have hw := blockMap_sector_injective hi hc (cap_core ..) he'
  exact angle_ne i (congrArg (·.1.2) hw.symm)

private theorem exceptional_avoid {s : Sector} (hs : s.fan = 4)
    {w : CornerCoord} (hw : w.OnCore) {z : Coord} (hz : z ∈ axis) :
    blockMap (sectorMap s w) ≠ tube z := by
  intro he
  obtain ⟨i, _, hf, _⟩ := corner_obs s hw hz he
  exact join_nonexc i (hf.symm.trans hs)

private theorem axis_injective : axis.InjOn tube := by
  intro z hz z' hz' he
  rcases classify_axis hz with ⟨b, s, θ, hs, hy, hzy, hy'⟩ | ⟨i, θ, hzy, hy'⟩
  · obtain ⟨s', θ', hs', hz', he'⟩ := X_unique hy hz' (hy'.symm.trans he)
    rw [hzy, hz', central_injective b hs hs' he']
  · obtain ⟨j, θ', hf, hz', he'⟩ := corner_obs _ (cap_core ..) hz' (hy'.symm.trans he)
    have hij := join_fan_injective i j hf
    subst j
    have hθ : θ = θ' := congrArg (·.2.2)
      (blockMap_sector_injective (join_nonexc i) (cap_core ..) (cap_core ..) he')
    rw [hzy, hz', hθ]

/-! ## Shrink for injectivity and separation -/

private theorem separate {X : Type*} [TopologicalSpace X]
    {f g : X → blockManifold} {x y : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g y) (hne : f x ≠ g y) :
    ∀ᶠ z in 𝓝 (x, y), f z.1 ≠ g z.2 := by
  have h : Tendsto (fun z => (f z.1, g z.2)) (𝓝 (x, y)) (𝓝 (f x, g y)) :=
    (Tendsto.comp hf (continuous_fst.tendsto (x, y))).prodMk_nhds
      (Tendsto.comp hg (continuous_snd.tendsto (x, y)))
  exact h.eventually (isClosed_diagonal.isOpen_compl.eventually_mem hne)

theorem injective_small : ∀ᶠ r in 𝓝[>] (0 : ℝ), (tubeDomain r).InjOn tube := by
  suffices h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ tubeDomain r, ∀ z' ∈ tubeDomain r, tube z = tube z' → z = z' from h
  apply tubeDomain_pair
  intro z hz z' hz'
  by_cases he : tube z = tube z'
  · have he := axis_injective hz hz' he
    subst z'
    obtain ⟨f, h⟩ := localDiffeomorphismAt_axis hz
    filter_upwards [continuous_fst.continuousAt.eventually h.left,
      continuous_snd.continuousAt.eventually h.left] with w h1 h2 he
    exact h1.symm.trans ((congrArg f he).trans h2)
  · filter_upwards [separate (localDiffeomorphismAt_axis hz).continuousAt (localDiffeomorphismAt_axis hz').continuousAt he]
      with _ h he
    exact False.elim (h he)

theorem exceptional_small : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ s : Sector, s.fan = 4 → ∀ w ∈ tubeDomain r, ∀ z ∈ tubeDomain r, blockMap (sectorMap s w) ≠ tube z := by
  rw [eventually_all]
  intro s
  by_cases hs : s.fan = 4
  · apply Eventually.mono ?_
      (fun _ (h : ∀ w ∈ tubeDomain _, ∀ z ∈ tubeDomain _, blockMap (sectorMap s w) ≠ tube z) _ => h)
    apply tubeDomain_pair
    intro w hw z hz
    exact separate
      ((localDiffeomorphismAt_blockMap (corner_core s hw)).continuousAt.comp
        (localDiffeomorphismAt_sectorMap s (onCore_box hw)).continuousAt)
      (localDiffeomorphismAt_axis hz).continuousAt (exceptional_avoid hs hw hz)
  · exact Eventually.of_forall fun _ hs' => False.elim (hs hs')

/-! ## Tube occupancy for positive u -/

private theorem branch_interior (b : Bool) {z : ChartDomain}
    (hp : |z.1.1| < width) (hu : |z.2.1| < width)
    (hs : |z.1.2| < 1/4) (hu0 : 0 < z.2.1) :
    branch b z ∈ interior core := by
  have he := (Pants.seamChart_interior 0 (Pants.mem_seamDomain hp hs.le)).mpr hs
  have hc := (Pants.cuff_interior 0 hu).mpr hu0
  rw [BlockPoint.mem_interior]
  cases b
  · exact ⟨he, hc⟩
  · exact ⟨hc, he⟩

private theorem branch_tipA (i : Bool) {p : ℝ} (hp : |p| < width)
    {c : ℝ × UnitAddCircle} (hc : cuff 0 c ∈ interior Pants.core) :
    branch false ((p, edgeEndpoint i), c) ∈ Single true (join i).edge := by
  rw [branch_A, seamChart_tip i hp]
  exact ⟨((0, angle i p 0), cuff 0 c), ⟨rfl, hc⟩, rfl⟩

private theorem branch_tipB (i : Bool) {p : ℝ} (hp : |p| < width)
    {c : ℝ × UnitAddCircle} (hc : cuff 0 c ∈ interior Pants.core) :
    branch true ((p, edgeEndpoint i), c) ∈ Single false (join i).edge := by
  change _ ∈ secondSingle (join i).edge.dst
  rw [branch_B, seamChart_tip i hp,
    show (join i).edge.dst = ⟨true, lip i⟩ by cases i <;> rfl]
  exact ⟨((0, angle i p 0), cuff 0 c), ⟨rfl, hc⟩, rfl⟩

private theorem block_branch (b : Bool) (y : ChartDomain) : (branch b y).block = b := by cases b <;> rfl

theorem Glue.preimage {r} (g : Glue r) {z : Coord} (hz : z ∈ tubeDomain r) (hu0 : 0 < z.2.1)
    {x : BlockPoint} (hx : x ∈ core) (heq : blockMap x = tube z) :
    ∃ y, branch x.block y = x ∧ toTubeCoordinates x.block y = z ∧ |y.1.2| ≤ 1/4 := by
  rcases pieces z with ⟨b, y, rfl, hs⟩ | ⟨i, p, c, rfl⟩
  · obtain ⟨hp, hu⟩ := (toTubeCoordinates_tubeDomain ..).mp hz
    rw [toTubeCoordinates_snd] at hu0
    have he := heq.trans (g.formula b hp hu hs.le)
    have hi := branch_interior b (hp.trans g.small) (hu.trans g.small) hs hu0
    rw [interior_uniq hi hx he, block_branch]
    exact ⟨_, rfl, rfl, hs.le⟩
  · obtain ⟨hp, hu⟩ := (toTubeCoordinates_tubeDomain ..).mp hz
    change |p| < r at hp
    change |c.1| < r at hu
    have hc : cuff 0 c ∈ interior Pants.core :=
      (Pants.cuff_interior 0 (hu.trans g.small)).mpr hu0
    have he := heq.trans (g.formula false hp hu (tip_abs i).le)
    rw [toTubeCoordinates_tip] at heq
    have hp' : |-p| < r := by rwa [abs_neg]
    have he' := heq.trans (g.formula true hp' hu (tip_abs i).le)
    rcases q_triple (branch_tipA i (hp.trans g.small) hc)
      (branch_tipB i (hp'.trans g.small) hc) hx he he' with rfl | rfl
    · exact ⟨_, rfl, rfl, (tip_abs i).le⟩
    · rw [toTubeCoordinates_tip]
      exact ⟨_, rfl, rfl, (tip_abs i).le⟩

theorem Glue.wall {r} (g : Glue r) {z : Coord} (hz : z ∈ tubeDomain r) (hu : 0 < z.2.1)
    {x : BlockPoint} (hx : x ∈ core) (heq : blockMap x = tube z) :
    let pair := if x.block then x.coordinates.swap else x.coordinates
    Pants.depth 0 pair.2 = z.2.1 ∧ pair.1 ∉ Pants.band 0 := by
  obtain ⟨y, hb, rfl, hs⟩ := g.preimage hz hu hx heq
  rw [toTubeCoordinates_snd, ← hb]
  generalize x.block = b at *
  have hz := (toTubeCoordinates_tubeDomain ..).mp (tubeDomain_mono g.small.le hz)
  have hc := Pants.depth_cuff 0 hz.2
  have he : seamChart 0 y.1 ∉ Pants.band 0 := Set.disjoint_left.mp
    (Pants.seamCollar_disjoint_band 0) (Pants.seamChart_mem_seamCollar 0 (Pants.mem_seamDomain hz.1 hs))
  cases b <;> exact ⟨hc, he⟩

/-! ## Assembly -/

theorem sound_small : ∀ᶠ r in 𝓝[>] (0 : ℝ), TubeConditions r := by
  filter_upwards [glue, localDiffeomorphismAt_small, injective_small, exceptional_small] with r g hl hi he
  exact {
    pos := g.pos
    small := g.small
    rot := g.rot
    localDiffeomorphismAt_toTubeCoordinates := laToTubeCoordinates
    la := hl _
    injective := hi
    tube_toTubeCoordinates := g.tube_toTubeCoordinates
    preimage := g.preimage
    wall := g.wall
    exc_disjoint := by
      rintro s hs w hw ⟨z, hz, heq⟩
      exact he s hs w hw z hz heq.symm
    interior := interior_not_hub
    face := face_not_hub
    faceA := faceA
    faceB := faceB
    sector_zero := sector_zero
    north := by
      intro p u hp hu θ
      exact g.tip_formula true hp (c := (u, θ)) hu
    north_other := g.north_other
  }

end Yamabe.Surgery.ArcTorus.TubeCharts

namespace Yamabe.Surgery.ArcTorus

open TubeCharts

public theorem tube_spec : TubeConditions radius := radius_spec sound_small.exists

end Yamabe.Surgery.ArcTorus

end

end OAI
