module

public import OAI.Yamabe.Surgery.ArcTorus.TubeData
public import OAI.Yamabe.Surgery.ArcTorus.TubeCoordinates
import OAI.Yamabe.Surgery.CornerFans
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Surgery.Pants.Collar
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Surgery.ArcTorus.ChartDifferential

namespace OAI

/-!
Matching tube branches. The only joins occur at ear tips: cuffs 1–6 and
2–7. Near each tip, `mirror` reflects across the tip; the two branches
match by the corresponding sector transition.
-/

@[expose] public section
noncomputable section

namespace Yamabe.Surgery.ArcTorus.TubeCharts
open Set Filter Topology
open Manifolds BlockPoint
open Klein (width)
open Pants (seamChart cuff)

structure Glue (r : ℝ) : Prop where
  pos : 0 < r
  small : r < width
  rot : r < Seam.rotLo
  turn (s : Sector) {z : CornerCoord} (hz : z ∈ tubeDomain r) :
    blockMap (sectorMap s z) = blockMap (sectorMap s.next (s.turn z))
  tube_toTubeCoordinates (b : Bool) {z : ChartDomain}
    (hp : |z.1.1| < r) (hu : |z.2.1| < r) (hs : |z.1.2| ≤ 1 / 4 + r) :
    tube (toTubeCoordinates b z) = blockMap (branch b z)

/-- Joining corner sector in A at tip i. -/
def join (i : Bool) : Sector := ⟨⟨false, lip i⟩, 0⟩

theorem join_nonexc : ∀ i, (join i).fan ≠ 4 := by decide
theorem join_fan_injective : ∀ i j, (join i).fan = (join j).fan → i = j := by decide

private theorem join_next (i : Bool) :
    (join i).next = ⟨⟨true, 0⟩, lip i⟩ := by cases i <;> rfl

private theorem join_turn (i : Bool) (d c : ℝ × UnitAddCircle) :
    (join i).turn (d, c) = (c, -d) := by
  have hs : (join i).edge.sign = 1 := by cases i <;> rfl
  have ht : (join i).edge.twist (join i).cuff = 0 := by cases i <;> rfl
  have hh : (join i).edge.shift (join i).cuff = 0 := by cases i <;> rfl
  simp [Sector.turn, hs, ht, hh]
  rfl

private abbrev northLeft := (⟨⟨false, 0⟩, 2⟩ : Sector)

private theorem northLeft_next : northLeft.next = join true := rfl

private theorem northLeft_turn (u : ℝ) (θ α : UnitAddCircle) :
    northLeft.turn ((-u, θ), (0, -α)) = ((0, α), (u, θ)) := by
  have hs : northLeft.edge.sign = -1 := rfl
  have ht : northLeft.edge.twist northLeft.cuff = 0 := rfl
  have hh : northLeft.edge.shift northLeft.cuff = 0 := rfl
  simp [Sector.turn, hs, ht, hh]

private theorem rot_pos : 0 < Seam.rotLo := by norm_num [Seam.rotLo]

private def ValidRotation (a : ℝ) : Prop :=
  ∀ (s : Sector) (z : CornerCoord), z ∈ tubeDomain a →
    blockMap (sectorMap s z) = blockMap (sectorMap s.next (s.turn z))

private theorem exists_validRotation : ∃ a, 0 < a ∧ ValidRotation a := by
  suffices h : ∀ᶠ a in 𝓝[>] (0 : ℝ), ValidRotation a from
    ((show ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a from self_mem_nhdsWithin).and h).exists
  unfold ValidRotation
  rw [eventually_all]
  intro s
  apply tubeDomain_single
  intro z hz
  let p := DevelopedSector.base s
  have hcore : (p.undevelop z).OnCore := by
    rw [← DevelopedSector.develop_onCore_iff p, p.develop_undevelop]; exact hz
  filter_upwards [p.continuous_undevelop.continuousAt.eventually
    (blockMap_developedSector_germ p.fan_next.symm hcore)] with w hw
  change blockMap (sectorMap p.sector (p.develop (p.undevelop w))) =
    blockMap (sectorMap p.next.sector (p.next.develop (p.undevelop w))) at hw
  rw [DevelopedSector.sector_next, DevelopedSector.develop_next, DevelopedSector.develop_undevelop] at hw
  exact hw

theorem branch_A (x : ℝ × ℝ) (c : ℝ × UnitAddCircle) :
    branch false (x, c) = ⟨false, seamChart 0 x, cuff 0 c⟩ := rfl

theorem branch_B (x : ℝ × ℝ) (c : ℝ × UnitAddCircle) :
    branch true (x, c) = ⟨true, cuff 0 c, seamChart 0 x⟩ := rfl

private structure Valid (r : ℝ) (x : ChartDomain) : Prop where
  p : |x.1.1| < r
  u : |x.2.1| < r
  s : |x.1.2| ≤ 1/4 + r

private def Compatible (r : ℝ) (b b' : Bool) : Prop :=
  ∀ (x y : ChartDomain), Valid r x → Valid r y →
    toTubeCoordinates b x = toTubeCoordinates b' y →
      blockMap (branch b x) = blockMap (branch b' y)

private theorem Compatible.symm {r : ℝ} {b b' : Bool} (h : Compatible r b b') :
    Compatible r b' b :=
  fun x y hx hy he => (h y x hy hx he.symm).symm

private theorem compatible_self {r : ℝ} (hr : r < 1/4) (b : Bool) : Compatible r b b := by
  intro x y hx hy he
  rw [toTubeCoordinates_same hr b hx.s hy.s he]

theorem small_lt {a : ℝ} (ha : 0 < a) : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < a :=
  eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ha)

private theorem tiny : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1/4 := small_lt (by norm_num)
private theorem positive : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin

private theorem compatible_AB :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Compatible r false true := by
  obtain ⟨a, ha, ht⟩ := exists_validRotation
  filter_upwards [paired_tips ha, small_lt ha, tiny] with r hp hra hr
  intro x y hx hy he
  obtain ⟨x, c⟩ := x
  obtain ⟨i, rfl, htip⟩ := toTubeCoordinates_diff hr hx.s hy.s he
  obtain ⟨d, hd, he, hm⟩ := hp i x hx.p htip
  rw [branch_A, branch_B, he, hm]
  have eq := ht (join i) (d, c) ⟨hd, hx.u.trans hra⟩
  rw [join_turn, join_next] at eq
  exact eq

private theorem compatible_all :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b b', Compatible r b b' := by
  filter_upwards [compatible_AB, tiny] with r hc hr
  rintro (_ | _) (_ | _)
  · exact compatible_self hr false
  · exact hc
  · exact hc.symm
  · exact compatible_self hr true

theorem glue : ∀ᶠ r in 𝓝[>] (0 : ℝ), Glue r := by
  obtain ⟨a, ha, ht⟩ := exists_validRotation
  filter_upwards [compatible_all, small_lt ha, positive, small_lt width_pos, small_lt rot_pos]
    with r hc hra hr hwidth hrot
  refine ⟨hr, hwidth, hrot, fun s z hz => ht s z (tubeDomain_mono hra.le hz), ?_⟩
  intro b x hp hu hs
  obtain ⟨b', y, he, hy, heq⟩ := tube_has_branch (toTubeCoordinates b x)
  rw [heq]
  have hz := (toTubeCoordinates_tubeDomain b x).mpr ⟨hp, hu⟩
  rw [← he, toTubeCoordinates_tubeDomain] at hz
  exact hc b' b y x ⟨hz.1, hz.2, hy.trans (le_add_of_nonneg_right hr.le)⟩ ⟨hp, hu, hs⟩ he

/-! ## Tube formulas -/

variable {r : ℝ}

theorem Glue.formula (g : Glue r) (b : Bool) {x : ChartDomain}
    (hp : |x.1.1| < r) (hu : |x.2.1| < r) (hs : |x.1.2| ≤ 1/4) :
    tube (toTubeCoordinates b x) = blockMap (branch b x) :=
  g.tube_toTubeCoordinates b hp hu (hs.trans (le_add_of_nonneg_right g.pos.le))

theorem branch_tip (i : Bool) {p : ℝ} (hp : |p| < width) (c : ℝ × UnitAddCircle) :
    branch false ((p, edgeEndpoint i), c) = sectorMap (join i) ((0, angle i p 0), c) := by
  rw [branch_A, seamChart_tip i hp]
  rfl

theorem Glue.tip_formula (g : Glue r) (i : Bool) {p : ℝ} (hp : |p| < r)
    {c : ℝ × UnitAddCircle} (hu : |c.1| < r) :
    tube (toTubeCoordinates false ((p, edgeEndpoint i), c)) =
      blockMap (sectorMap (join i) ((0, angle i p 0), c)) := by
  rw [g.formula false hp hu (tip_abs i).le, branch_tip i (hp.trans g.small)]

theorem Glue.north_other (g : Glue r) {p u : ℝ} (hp : |p| < r) (hu : |u| < r) (θ : UnitAddCircle) :
    tube ((p, ↑(1 / 4 : ℝ)), (u, θ)) =
      blockMap (sectorMap ⟨⟨false, 0⟩, 2⟩
        ((-u, θ), (0, ↑(-(1 / 2 + Pants.dev p 0) : ℝ)))) := by
  have hz : ((-u, θ), (0, -angle true p 0)) ∈ tubeDomain r :=
    ⟨by simpa only [abs_neg] using hu, by simpa only [abs_zero] using g.pos⟩
  have h := g.turn northLeft hz
  rw [northLeft_turn, northLeft_next] at h
  rw [AddCircle.coe_neg]
  exact (g.tip_formula true hp (c := (u, θ)) hu).trans h.symm

/-! ## Tube local diffeomorphism -/

theorem localDiffeomorphismAt_branch (b : Bool) {x : ChartDomain}
    (he : x.1 ∈ Pants.seamDomain) (hc : |x.2.1| < width) : LocalDiffeomorphismAt ⊤ (branch b) x := by
  have h := (Pants.seamChart_invLocalDiffeomorphismAt 0 he).localDiffeomorphismAt.prodMap (Pants.cuff_invLocalDiffeomorphismAt 0 hc).localDiffeomorphismAt
  cases b
  · exact (localDiffeomorphismAt_mk false _).comp h
  · exact (localDiffeomorphismAt_mk true _).comp (LocalDiffeomorphismAt.swap.comp h)

theorem Glue.germ (g : Glue r) (b : Bool) {x : ChartDomain}
    (hp : |x.1.1| < r) (hu : |x.2.1| < r) (hs : |x.1.2| ≤ 1/4) :
    tube ∘ toTubeCoordinates b =ᶠ[𝓝 x] blockMap ∘ branch b := by
  have hs' : |x.1.2| < 1/4 + r := hs.trans_lt (lt_add_of_pos_right _ g.pos)
  filter_upwards [continuous_fst.fst.abs.continuousAt.eventually (gt_mem_nhds hp),
    continuous_snd.fst.abs.continuousAt.eventually (gt_mem_nhds hu),
    continuous_fst.snd.abs.continuousAt.eventually (gt_mem_nhds hs')]
    with y hp hu hs
  exact g.tube_toTubeCoordinates b hp hu (le_of_lt hs)

private theorem branch_core (b : Bool) {x : ChartDomain}
    (hp : |x.1.1| < width) (hu : |x.2.1| < width)
    (hs : |x.1.2| ≤ 1/4) (hu0 : 0 ≤ x.2.1) :
    branch b x ∈ core := by
  have he : seamChart 0 x.1 ∈ Pants.core :=
    (Pants.seamChart_core 0 (Pants.mem_seamDomain hp hs)).mpr hs
  have hc : cuff 0 x.2 ∈ Pants.core := (Pants.cuff_core 0 hu).mpr hu0
  cases b
  · exact ⟨he, hc⟩
  · exact ⟨hc, he⟩

theorem localDiffeomorphismAt_axis {z : Coord} (hz : z ∈ axis) : LocalDiffeomorphismAt ⊤ tube z := by
  obtain ⟨r, g⟩ := glue.exists
  obtain ⟨b, x, rfl, hs⟩ := exists_toTubeCoordinates z
  obtain ⟨hp, hu⟩ := (toTubeCoordinates_tubeDomain b x).mp (axis_subset_tubeDomain g.pos hz)
  have he := g.germ b hp hu hs
  have hp' := hp.trans g.small
  have hu' := hu.trans g.small
  have hb := localDiffeomorphismAt_branch b (x := x) (Pants.mem_seamDomain hp' hs) hu'
  have hq := localDiffeomorphismAt_blockMap (branch_core b (x := x) hp' hu' hs ((toTubeCoordinates_axis b x).mp hz).2.ge)
  exact LocalDiffeomorphismAt.of_comp_right ((hq.comp hb).congr he) (laToTubeCoordinates b x)

theorem localDiffeomorphismAt_small : ∀ᶠ r in 𝓝[>]
    (0 : ℝ), ∀ z ∈ tubeDomain r, LocalDiffeomorphismAt ⊤ tube z :=
  tubeDomain_single (fun _ hz => (localDiffeomorphismAt_axis hz).eventually)

/-- Split at the tips: points off the tips, or conveniently in branch A. -/
theorem pieces (z : Coord) :
    (∃ b x, toTubeCoordinates b x = z ∧ |x.1.2| < 1/4) ∨
    (∃ i p c, toTubeCoordinates false ((p, edgeEndpoint i), c) = z) := by
  obtain ⟨b, ⟨⟨p, s⟩, c⟩, rfl, hs⟩ := exists_toTubeCoordinates z
  rcases lt_or_eq_of_le hs with h | h
  · exact Or.inl ⟨_, _, rfl, h⟩
  · change |s| = 1/4 at h
    obtain ⟨i, rfl⟩ := exists_tip h
    right
    cases b
    · exact ⟨_, _, _, rfl⟩
    · exact ⟨i, -p, c, by rw [toTubeCoordinates_tip, neg_neg]⟩

end Yamabe.Surgery.ArcTorus.TubeCharts

end

end

end OAI
