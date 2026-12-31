module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage.Breeze
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.MeshBasic
import OAI.NumberTheory.Langlands.BandGrid
import OAI.NumberTheory.Langlands.Win.WinLaw
import OAI.NumberTheory.Langlands.Layout.Align

/-!
# One port

Slot and orbit arrays on every interval. Slot-array tension. Launch scene.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage

open Arena

open Sparse Restr Incidence Real
open scoped Ac

variable {V A G : Type} {P : PhaseData G}
variable {C : Ac.{0}} [Abel C] [Measured C]
variable [Fintype A] {s : Sky C V A P} {b : Board} {h : b.High}

theorem Chart.high_pos [Finite G] (m : Chart P) {H : ℝ} (pos : 0 < H) :
    0 < m.Q.highOrd H :=
  m.sheet.toGood.highOrd_pos pos

theorem Sky.short [Nonempty G] (s : Sky C V A P) (m : Chart P) {i} {J : Band G}
    (h : J ≤ Band.Ico (m.Q.cell i).lo (m.Q.cell i).hi) :
    s.W.Short J := by
  have pos := m.sheet.partition.pos i
  refine (Band.span_mono h).trans (le_trans ?_ s.base.span)
  rw [Band.span, Band.left_Ico pos, Band.right_Ico pos]
  exact m.sheet.fine i

theorem Sky.slot_short [Nonempty G] (s : Sky C V A P) (m : Chart P) (i : m.Slot) :
    s.W.Short (m.Q.slotBand i) :=
  s.short m (i := i.1) (fun _ hp => hp.1)

theorem Sky.piece_short [Nonempty G] (s : Sky C V A P) (m : Chart P) (i : m.Piece) :
    s.W.Short (m.Q.pieceBand P i) :=
  s.short m (i := i.1) (fun _ hp => hp.1)

/-- A station of positive width. -/
structure Port (s : Sky C V A P) extends Station A where
  ok : toStation.Ok s.W s.v
  pos : 0 < H

open Classical

/-- Group an array. -/
def group {X : C} {ι κ : Type} [Fintype ι] (f : ι → κ) (T : ι → Sb X) (i : κ) : Sb X :=
  (Finset.univ.filter (fun j => f j = i)).sup T

section
variable {X : C} {ι κ : Type} [Fintype ι] (f : ι → κ) (T : ι → Sb X)
omit [Measured C]

theorem le_group (j) : T j ≤ group f T (f j) :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

theorem group_le {i} {U} (h : ∀ j, f j = i → T j ≤ U) : group f T i ≤ U :=
  Finset.sup_le (fun j hj => h j (Finset.mem_filter.mp hj).2)

end

omit [Measured C] in
private theorem cut_lifts {I J : Zone} (sub : J.Sub I) {X Y : Win C}
    (e : Win.Exact X) (f : Mor X Y) :
    (f.seg J.lo J.hi).range ≤ (I.cut J Y).push (f.seg I.lo I.hi).range := by
  rintro _ ⟨x, rfl⟩
  have mem : x ∈ (I.cut J X).range := by rw [Zone.range_cut sub e]; trivial
  obtain ⟨z, hz⟩ := mem
  exact ⟨_, ⟨z, rfl⟩, Zone.maps_cut sub f hz⟩


namespace Port

variable (p : Port s)

abbrev z := p.toStation
abbrev slab := s.loc.slab p.x

theorem width_nonneg : 0 ≤ width p.x := by rw [p.ok.width]; exact p.pos.le

theorem law : Win.Law p.slab (s.n * p.H) := by
  rw [← p.ok.width]
  exact s.base.basic.slab p.width_nonneg

theorem len_at (I : Zone) : len C (I.atW p.slab) = I.size * (s.n * p.H) :=
  I.len_at p.law

theorem len_full : len C (s.full.atW p.slab) = p.H := by
  rw [p.len_at, ← mul_assoc, s.one, one_mul]

variable (m : Chart P) (I : Zone)

theorem packs : s.loc.Packs s.n p.z m.Q P I.lo I.hi :=
  (s.packed p.ok).packs m.sheet I.le

def layout : Layout (I.atW p.slab) m.Slot :=
  s.loc.slotLayout p.z m.Q I.lo I.hi

def split : Split (I.atW p.slab) m.Piece :=
  (p.packs m I).split

abbrev atom (i : m.Slot) : Sb (I.atW p.slab) := ((s.loc.slotEmit p.z m.Q i).seg I.lo I.hi).range

abbrev emit (i : m.Piece) :
    Mor (I.atW (s.loc.pieceJet p.z m.Q P i)) (I.atW p.slab) :=
  (s.loc.pieceEmit p.z m.Q P i).seg I.lo I.hi

theorem block (i) : (p.split m I).block i = (p.emit m I i).range :=
  (p.packs m I).pieceSplit i

theorem image (i) : (p.layout m I).image i = p.atom m I i := by
  simp [Layout.image, layout, PlaceDiagram.slotLayout, ← Mor.range_seq,
    PlaceDiagram.slotPack, atom]

theorem spans : (len C).Spans (p.atom m I) ((p.layout m I).defect (len C)) := by
  intro B hB
  have rng : (p.layout m I).pack.range ≤ B := by
    let f : Mor (p.layout m I).obj (I.atW p.slab) := s.loc.slotPack p.z m.Q I.lo I.hi
    change f.asRel.range ≤ B
    rw [RelA.range_asRel, ← Mor.push_top, Mor.push_le_iff]
    refine (p.layout m I).split.stable_top.le_of_block (fun i => ?_)
    rw [top_inf_eq, ← Mor.push_le_iff, ← RelA.asRel_push]
    exact (p.image m I i).trans_le (hB i)
  have hr := ((p.layout m I).pack.rank_le_range (len C)).trans ((len C).sb_mono rng)
  exact (sub_le_sub_left hr _).trans ((p.layout m I).pack.tgt_le_defect _)

theorem defect (q : Dial) {d} (ready : m.Ready q p.H d) (th : d ≤ I.size) :
    (p.layout m I).defect (len C) ≤ q.γ * len C (I.atW p.slab) := by
  obtain ⟨b, con, bd⟩ := ready
  rw [p.len_at, ← mul_assoc]
  refine ((p.packs m I).slot_defect con).trans ?_
  calc
    _ = (100 * m.Q.highOrd p.H * b * exp m.Q.I.hi) * (s.n * p.H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (bd.trans (mul_le_mul_of_nonneg_left th q.gamma_pos.le))
      (mul_nonneg s.base.weight.le p.pos.le)


def high (w : Wing P b h) : Layout (I.atW p.slab) (b.H h) :=
  (p.layout w.chart I).map w.tag

def slot (w : Wing P b h) : b.H h → Sb (I.atW p.slab) :=
  group w.tag (p.atom w.chart I)

def orbit (w : Wing P b h) : Split (I.atW p.slab) (b.O h) :=
  (p.split w.chart I).map w.orbit

theorem le_slot (w : Wing P b h) (i) : p.atom w.chart I i ≤ p.slot I w (w.tag i) :=
  le_group ..

theorem slot_image (w : Wing P b h) (v) : p.slot I w v ≤ (p.high I w).image v :=
  group_le _ _ (by
    rintro i rfl
    rw [← p.image]
    exact Layout.image_le_map _ w.tag _)

theorem le_orbit (w : Wing P b h) (j) :
    (p.split w.chart I).block j ≤ (p.orbit I w).block (w.orbit j) :=
  (p.split w.chart I).block_le_part (Set.mem_preimage.mpr rfl)

theorem slot_orbit (w : Wing P b h) (v) :
    p.slot I w v ≤ (p.orbit I w).block (b.orb h v) := by
  refine group_le _ _ ?_
  rintro i rfl
  rw [w.tag_ok]
  refine le_trans ?_ (p.le_orbit I w _)
  rw [block]
  exact (p.packs w.chart I).slot_le i

variable [Finite G] [Nonempty G] {I}

theorem piece_law (j) :
    Win.Law (s.loc.pieceJet p.z m.Q P j)
      (s.n * mass (m.Q.highOrd p.H) (m.Q.pieceBand P j)) :=
  s.base.basic.jet _ (m.high_pos p.pos).le (s.piece_short _ _)

theorem slot_cut {J} (sub : J.Sub I) (w : Wing P b h) (v) :
    p.slot J w v ≤ (I.cut J p.slab).push (p.slot I w v) := by
  refine group_le _ _ ?_
  rintro i rfl
  have e := s.base.basic.jet p.hub (w.chart.high_pos p.pos).le (s.slot_short w.chart i)
  exact (cut_lifts sub e.toExact (s.loc.slotEmit _ _ _)).trans
    (RelA.push_mono _ (p.le_slot I w i))

theorem orbit_cut {J} (sub : J.Sub I) (w : Wing P b h) (o) :
    (p.orbit J w).block o ≤ (I.cut J p.slab).push ((p.orbit I w).block o) := by
  refine (p.split w.chart J).part_le _ ?_
  intro j e
  obtain rfl : w.orbit j = o := e
  refine le_trans ?_ (RelA.push_mono _ (p.le_orbit I w j))
  rw [block, block]
  exact cut_lifts sub (p.piece_law w.chart j).toExact _

end Port

namespace Hull

variable {H floor : ℝ} {z : Station A} {c : Course P b H floor} (u : Hull s z c)

def port : Port s := ⟨z, u.ok, by rw [u.eqH]; exact zero_lt_one.trans_le c.wide⟩

include u
theorem mass : len C (s.full.atW (s.loc.slab z.x)) = z.H := u.port.len_full

theorem slot_spans (I : Zone) (h)
    (ok : I.size ∈ c.dial.pace.thick ∨ b.Late h ∧ I.size ∈ c.dial.pace.thin) :
    (len C).Spans (u.port.slot I (c.wing h)) (c.dial.γ * len C (I.atW u.port.slab)) := by
  by_cases e : I.size = 0
  · intro B _
    rw [u.port.len_at, e, zero_mul, mul_zero]
    exact sub_nonpos.mpr ((len C).sb_nonneg _)
  refine ((u.port.spans _ I).via (fun _ hB i =>
    (u.port.le_slot I (c.wing h) i).trans (hB _))).mono ?_
  rcases ok with g|⟨late, eq|g⟩
  · apply u.port.defect _ _ _ _ g
    rw [show u.port.toStation.H = H from u.eqH]; exact c.ready h
  · contradiction
  · apply u.port.defect _ _ _ _ g
    rw [show u.port.toStation.H = H from u.eqH]; exact c.late h late

theorem cost_le : u.ε ≤ c.dial.γ * len C (s.full.atW (s.loc.slab z.x)) := by
  rw [u.mass]
  linarith [u.small, mul_nonneg c.dial.gamma_pos.le u.ok.H_nonneg]

abbrev sceneCost : ℝ := c.dial.γ * len C (s.full.atW u.port.slab)

theorem edges (l h) : ∃ L : Layout (s.full.atW (s.loc.slab z.x)) (b.Edges l h),
    L.defect (len C) ≤ u.sceneCost ∧
    L.Refines (len C) (u.low l) (fun i => i.1.1) u.sceneCost ∧
    L.Refines (len C) (u.port.high s.full (c.wing h)) (fun i => i.1.2) u.sceneCost := by
  obtain ⟨E, _, f, g, M, valid, cost, left, right⟩ := u.stitch l h
  exact ⟨M.map (fun i => ⟨(f i, g i), valid i⟩), cost.trans u.cost_le,
    left.mono u.cost_le, right.mono u.cost_le⟩

def scene :
    Scene (len C) (s.full.atW (s.loc.slab z.x)) b (c.dial.γ * len C (s.full.atW u.port.slab)) where
  high h := u.port.high s.full (c.wing h)
  defect h := u.port.defect (c.wing h).chart s.full c.dial
    (by rw [show u.port.toStation.H = H from u.eqH]; exact c.ready h) u.thick
  low := u.low
  defect_low l := (u.defect l).trans u.cost_le
  edge l h := (u.edges l h).choose
  defect_edge l h := (u.edges l h).choose_spec.1
  left l h := (u.edges l h).choose_spec.2.1
  right l h := (u.edges l h).choose_spec.2.2

end Hull
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage
