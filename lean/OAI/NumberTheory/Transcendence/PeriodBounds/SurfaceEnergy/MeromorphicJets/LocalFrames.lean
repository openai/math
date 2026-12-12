module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.GraphEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.FrameCalculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.DiskGeometry

/-!
# Port coordinates and frames

Builds on Well.Ports, including also adapting Well.TranslatedPoints for leaky wet.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

variable {p : Port S} {x : S} {z : ℂ}
variable {ι : Type} {P : ι → Port S} {s : Seed S ι} {i j : ι}

lemma radius_ne (p : Port S) : (p.radius : ℂ) ≠ 0 := by exact_mod_cast p.radius_pos.ne'

def ratio (p : Port S) : ℂ ≃ₜ ℂ where
  toFun z := p.radius * z
  invFun z := z / p.radius
  left_inv z := mul_div_cancel_left₀ z (radius_ne p)
  right_inv z := mul_div_cancel₀ z (radius_ne p)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma place_zero (p : Port S) : place p 0 = p.center := by simp [place, Port.center]

lemma coord_add (p : Port S) (r : ℝ) (x : S) :
    coord (p.add r) x = coord p x / Real.exp r := by
  simp [coord, Port.radius_add, div_div]

lemma place_add (p : Port S) (r : ℝ) (z : ℂ) :
    place (p.add r) z = place p (Real.exp r * z) := by
  simp [place, Port.radius_add, mul_assoc]

lemma ratio_image (p : Port S) (r : ℝ) :
    ratio p '' closedBall 0 (Real.exp r) = closedBall 0 (p.add r).radius := by
  simpa [abs_of_pos p.radius_pos, Port.radius_add] using!
    smul_closedBall' (radius_ne p) (0 : ℂ) (Real.exp r)

lemma place_image (p : Port S) (r : ℝ) :
    place p '' closedBall 0 (Real.exp r) = (p.add r).disk := by
  rw [Port.disk, ← ratio_image, image_image]; rfl

lemma place_image_unit (p : Port S) : place p '' closedBall 0 1 = p.disk := by
  simpa using place_image p 0

lemma place_core (p : Port S) : place p '' ball 0 1 = p.core := by
  have : ratio p '' ball 0 1 = ball 0 p.radius := by
    simpa [abs_of_pos p.radius_pos] using! _root_.smul_ball (radius_ne p) (0 : ℂ) 1
  rw [Port.core, ← this, image_image]; rfl

lemma placeDisk (p : Port S) {r : ℝ} (hz : ‖z‖ ≤ Real.exp r) :
    place p z ∈ (p.add r).disk := by
  rw [← place_image]
  exact ⟨z, by simpa, rfl⟩

lemma placeUnit (p : Port S) (hz : ‖z‖ ≤ 1) : place p z ∈ p.disk := by
  rw [← place_image_unit]
  exact ⟨z, by simpa, rfl⟩

variable [IsSurface S]

/-- Unit coordinate chart. Forward `place`, backward `coord`. -/
def deck (p : Port S) : Tile S :=
  .ofHol (p.tile.symm.transHomeomorph (ratio p).symm).symm
    (fun z hz => (p.tile.hol hz).comp z (holAt_iff_analyticAt.mpr
      (analyticAt_const.mul analyticAt_id)))

lemma deck_disk {r : ℝ} (hp : (p.add r).sound) :
    closedBall 0 (Real.exp r) ⊆ (deck p).source :=
  image_subset_iff.mp ((ratio_image p r).symm ▸ hp)

lemma deck_unit (hp : p.sound) : closedBall 0 1 ⊆ (deck p).source := by
  simpa using deck_disk (p := p) (r := 0) (by simpa)

lemma diskDeck {r : ℝ} (hp : (p.add r).sound) (hz : ‖z‖ ≤ Real.exp r) :
    z ∈ (deck p).source := deck_disk hp (by simpa)

lemma unitDeck (hp : p.sound) (hz : ‖z‖ ≤ 1) : z ∈ (deck p).source :=
  deck_unit hp (by simpa)

lemma zeroDeck (hp : p.sound) : 0 ∈ (deck p).source := unitDeck hp (by simp)

lemma coord_place (hz : z ∈ (deck p).source) : coord p (place p z) = z :=
  (deck p).left_inv hz

lemma place_coord (hx : x ∈ p.tile.target) : place p (coord p x) = x :=
  (deck p).right_inv hx

lemma coord_center (hp : p.sound) : coord p p.center = 0 := by
  rw [← place_zero p, coord_place (zeroDeck hp)]

lemma coordCoord (hx : x ∈ p.tile.target) : Coord (coord p) x :=
  coords (deck p) hx

lemma diskCoord (hp : p.sound) (hx : x ∈ p.disk) : Coord (coord p) x :=
  coordCoord (hp.disk_target hx)

lemma centerCoord (hp : p.sound) : Coord (coord p) p.center :=
  diskCoord hp p.center_mem_disk

omit [IsSurface S] in
lemma mem_disk_coord (hp : p.sound) (hx : x ∈ p.tile.target) :
    x ∈ p.disk ↔ ‖coord p x‖ ≤ 1 := by
  rw [← p.tile.right_inv hx, hp.mem_disk (p.tile.map_target hx),
    coord, p.tile.left_inv (p.tile.map_target hx)]
  simp [abs_of_pos p.radius_pos, div_le_one p.radius_pos]

omit [IsSurface S] in
lemma mem_core_coord (hp : p.sound) (hx : x ∈ p.tile.target) :
    x ∈ p.core ↔ ‖coord p x‖ < 1 := by
  rw [← p.tile.right_inv hx, hp.mem_core (p.tile.map_target hx),
    coord, p.tile.left_inv (p.tile.map_target hx)]
  simp [abs_of_pos p.radius_pos, div_lt_one p.radius_pos]

lemma leaky_disk (hp : p.sound) : ComponentwiseProper p.disk := by
  refine ⟨hp.compact, fun x h => ?_⟩
  have he : connectedComponent x = p.disk :=
    h.antisymm (hp.preconnected.subset_connectedComponent (h mem_connectedComponent))
  let := ChartedSpace.locallyPathConnectedSpace ℂ S
  have hfront := hp.frontier_disk
  rw [← he, (show IsClopen (connectedComponent x) from
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩).frontier_eq] at hfront
  exact (range_nonempty _).ne_empty hfront.symm

omit [IsSurface S] in
lemma wet_ne (hx : x ∈ wet P) (i : ι) : x ≠ (P i).center := by
  rintro rfl
  exact mem_sea.mp hx.2 i (P i).center_mem_core

omit [IsSurface S] in
lemma wet_eq [PreconnectedSpace S] [Nonempty ι] (P : ι → Port S) :
    wet P = sea P := by
  have h : Loaded P := fun _ => ⟨Classical.ofNonempty, by simp⟩
  change bay P ∩ sea P = _
  rw [h.bay, univ_inter]

omit [IsSurface S] in
lemma leaky_wet [CompactSpace S] (hp : Legal P) : ComponentwiseProper (wet P) := by
  refine ⟨((bay_clopen P).1.inter hp.isClosed_sea).isCompact, fun x h => ?_⟩
  obtain ⟨i, hi⟩ := (h mem_connectedComponent).1
  exact wet_ne (h hi) i rfl

omit [IsSurface S] in
lemma disk_sep (hp : Legal P) (hne : i ≠ j) (hx : x ∈ (P i).disk) :
    x ≠ (P j).center := by
  rintro rfl
  exact disjoint_left.mp (hp.disjoint hne) hx (P j).center_mem_disk

omit [IsSurface S] in
lemma center_inj (hp : Legal P) : Function.Injective (fun i => (P i).center) :=
  fun _ _ => not_imp_not.mp fun hne => disk_sep hp hne (Port.center_mem_disk _)

lemma Scope.Ready.domain [Finite ι] {t : Scope S} (ht : t.Ready s P) :
    ∃ U : Set S, IsOpen U ∧ wet P ⊆ U ∧ (∀ i, (P i).center ∉ U) ∧
      ∀ x ∈ U, Coord t.height x ∧ s.line.Frame t.frame x := by
  refine ⟨interior {x | (∀ i, x ≠ (P i).center) ∧
    Coord t.height x ∧ s.line.Frame t.frame x}, isOpen_interior, ?_,
    fun i hi => (interior_subset hi).1 i rfl, fun _ hx => (interior_subset hx).2⟩
  exact fun x hx => mem_interior_iff_mem_nhds.mpr
    ((eventually_all.mpr fun i => eventually_ne_nhds (wet_ne hx i)).and
      ((ht.coord x hx).eventually.and (ht.frame x hx).eventually))

lemma openFrame (L : Line S) (e : S → ℂ) : IsOpen {x | L.Frame e x} :=
  isOpen_iff_mem_nhds.mpr fun _ hx => Line.Frame.eventually hx

lemma Seed.Good.margin [Finite ι] (hs : s.Good P) (hp : Legal P) :
    ∃ b > 0, Legal (puff P b) ∧ s.Good (puff P b) := by
  obtain ⟨d, hd, h⟩ := hp.buffer
  obtain ⟨b, hb, hb', hh⟩ := ((gt_mem_nhds hd).and
    (eventually_all.mpr fun i => (hp.sound i).buffer (openFrame ..)
      (fun x hx => hs.frame i x hx))).exists_gt
  exact ⟨b, hb, h.puff_mono hb'.le, hs.acyclic, fun i _ hx => (hh i).2 hx⟩

section

variable [CompactSpace S] [ImmersionExistence]

lemma scope_exists (hp : Legal P) (s : Seed S ι) : ∃ t : Scope S, t.Ready s P := by
  obtain ⟨e,he⟩ := ImmersionExistence.frame (leaky_wet hp) s.line
  obtain ⟨g,hg⟩ := ImmersionExistence.curve (leaky_wet hp)
  exact ⟨⟨e,g⟩, he, hg⟩

lemma seed_exists (hp : Legal P) {L : Line S} (h : L.Acyclic) :
    ∃ s : Seed S ι, s.Good P ∧ s.line = L := by
  choose e he using fun i => ImmersionExistence.frame (leaky_disk (hp.sound i)) L
  exact ⟨⟨L,e⟩, ⟨h,he⟩, rfl⟩

lemma good_exists (hp : Legal P) : ∃ s : Seed S ι, s.Good P := by
  obtain ⟨s,hs,_⟩ := seed_exists hp ImmersionExistence.exists_acyclic.choose_spec
  exact ⟨s,hs⟩

end

/-- Context for working with meromorphic inputs. -/
structure Sound (s : Seed S ι) (P : ι → Port S) : Prop where
  legal : Legal P
  good : s.Good P

namespace Sound

omit [IsSurface S] in
lemma frames (H : Sound s P) : s.Frames P := H.good.frame

omit [IsSurface S] in
lemma frame (H : Sound s P) (i : ι) :
    s.line.Frame (s.portFrame i) (P i).center :=
  H.good.frame i _ (P i).center_mem_disk

lemma chart (H : Sound s P) (i : ι) :
    Coord (coord (P i)) (P i).center :=
  centerCoord (H.legal.sound i)

lemma zero (H : Sound s P) (i : ι) :
    coord (P i) (P i).center = 0 :=
  coord_center (H.legal.sound i)

lemma margin [Finite ι] (H : Sound s P) : ∃ b > 0, Sound s (puff P b) := by
  obtain ⟨b,hb,h₁,h₂⟩ := H.good.margin H.legal
  exact ⟨b,hb,h₁,h₂⟩

omit [IsSurface S] in
lemma base {b : ℝ} (Hb : Sound s (puff P b)) (hb : 0 ≤ b) : Sound s P :=
  ⟨Hb.legal.puff_base hb, Hb.good.acyclic, fun i x hx =>
    Hb.good.frame i x ((P i).disk_subset_add hb hx)⟩

end Sound

omit [IsSurface S] in
lemma place_read (p : Port S) (s : ℝ) (z : Circle) :
    place p (Real.exp s * (z : ℂ)) = p.read s z := by
  simp [place,Port.read,Port.radius_add,mul_assoc]

lemma placeWet {b : ℝ} (H : Legal (puff P b)) (i : ι)
    {w : ℂ} (lo : 1 ≤ ‖w‖) (hi : ‖w‖ ≤ Real.exp b) :
    place (P i) w ∈ wet P := by
  have hb : 0 ≤ b := Real.one_le_exp_iff.mp (lo.trans hi)
  have hx := placeDisk (P i) hi
  refine ⟨?_, mem_sea.mpr fun j hj => ?_⟩
  · obtain ⟨j,hj⟩ := H.disk_bay i hx
    exact ⟨j,hj⟩
  obtain rfl|hne := eq_or_ne i j
  · have ht := (mem_core_coord ((H.puff_base hb).sound i)
      ((H.sound i).disk_target hx)).mp hj
    rw [coord_place (diskDeck (H.sound i) hi)] at ht
    exact lo.not_gt ht
  exact disjoint_left.mp (H.disjoint hne) hx ((P j).disk_subset_add hb
    ((P j).core_subset_disk hj))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
