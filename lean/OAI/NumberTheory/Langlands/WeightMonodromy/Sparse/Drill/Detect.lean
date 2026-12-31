module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill.Taps
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.BaseBoard

import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.WinBasic
import OAI.NumberTheory.Langlands.BandGrid

/-!
# Detection

Low vertices read exactly in the board language (`pool`).
High vertices receive the slot readings. This works also at smaller
order; the joint slot readings nearly give age prefixes.

Obtain growing squares from the incidence engine.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill

open Restr Incidence
open scoped Ac

variable (d : Drill)

abbrev ℓ := len d.C
abbrev read : Mor d.X d.Y := d.r.baseRead d.D d.v d.z.x

abbrev book := atlas d.D d.W d.lab d.R d.z.x d.floor d.taps d.deep

/-- Vertex readings on the board. -/
def V (g) (i : (d.low g).Vert) : Sb d.X := d.read.pull (d.book.low (d.low g) i)

def U (j : d.high.Vert) : Sb d.X := d.read.pull (d.book.high d.high j)

/-- High vertices at smaller order. -/
def growing (s : ℝ) (j : d.high.Vert) : Sb d.X :=
  d.read.pull (vertex d.D d.W d.z.x d.floor d.lab
    (s * d.high.highOrd d.H) d.high d.deep j)

/-- Slot readings on the board. -/
def point (i : d.Q.Vert) : Sb d.X := ((d.p.slotEmit d.z d.Q i).seg d.a d.b).range

def joint (s : ℝ) : Sb d.X :=
  d.p.joint d.z.hub (fun _ => s * d.Q.highOrd d.H) d.Q.slotBand d.z.x d.a d.b

abbrev age (s : ℝ) : Sb d.X := d.p.age d.z d.Q d.P d.a d.b s

def δ := d.slot.defect d.ℓ

/-- Incidence error in square and growth. -/
def error := d.R.ε * d.H + d.δ

theorem V_eq (g) (i) :
    d.V g i = pool d.r d.D d.v d.z.x d.M d.K₀ d.h (d.lowEquiv g i) := by
  change d.read.pull (vertex _ _ _ _ _ ((basin d.h₀ g).lowOrd 1) _ _ i) = _
  rw [lowOrd_basin]
  rfl

theorem growing_one : d.growing 1 = d.U := by
  funext j
  rw [growing, one_mul]
  rfl

theorem joint_one : d.joint 1 = Finset.univ.sup d.point := by
  simp only [joint, one_mul]
  rfl

namespace Valid

variable {d} (hd : d.Valid)
include hd

theorem read_iso : d.read.IsIso := hd.diagram.baseRead_isIso d.v hd.wx

theorem read_pull_sb (S : Sb d.Y) :
    d.ℓ.sb (d.read.pull S) = d.ℓ.sb S := by
  rw [Length.sb_pull, hd.read_iso.epic.range, hd.read_iso.monic.ker, Length.sb_bot,
    add_zero, inf_top_eq]

theorem read_pull_sup {ι : Type} (s : Finset ι) (S : ι → Sb d.Y) :
    d.read.pull (s.sup S) = s.sup fun i => d.read.pull (S i) :=
  map_finset_sup hd.read_iso.iso.sub.symm s S

theorem len_age {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) : d.ℓ.sb (d.age s) = s * d.H :=
  (hd.packs.age_len hs).trans (by
    change d.r.world.n d.v * (d.r.top _ - d.r.base _) * _ = _
    rw [d.r.mul_sub, one_mul])

theorem joint_le_age {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) : d.joint s ≤ d.age s :=
  (hd.packs.slot_age hs).1

theorem len_joint {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    s * d.H - d.δ ≤ d.ℓ.sb (d.joint s) := by
  rw [← hd.len_age hs, sub_le_iff_le_add]
  exact (hd.packs.slot_age hs).2

private theorem slot_ray {J J' : Band d.K.G} (h : J ≤ J') (h' : d.W.Short J')
    {w} (hw : 0 ≤ w) :
    ((d.p.emit d.z.hub w J d.z.x).seg d.a d.b).range ≤
      d.read.pull (ray d.D d.W d.z.x d.floor w J' d.v (d.deep d.v)) := by
  rw [← Mor.push_le_iff, ← Mor.range_seq, ray, Diagram.test]
  have he : d.floor d.v = d.a := d.r.baseFloor_v _
  rw [he, ← hd.ok.hub]
  change (_ ≫ₐ d.D.read d.v d.z.x d.floor d.a d.b).range ≤ _
  have hle : d.b ≤ d.a + d.deep d.v := by
    exact add_le_add (le_refl d.a) d.height_le
  rw [← (hd.diagram.basic d.v).send_emit hd.wx le_rfl hd.ok.hub.ge hw le_rfl h h',
    Mor.seg_seq, Mor.seq_assoc, Mor.range_seq]
  apply le_trans (Mor.push_le_range ..)
  rw [← hd.diagram.ch_read d.v hd.wx le_rfl hle he.ge, ← Mor.seq_assoc,
    ← Mor.seg_nat _ le_rfl hle, Mor.seq_assoc, Mor.range_seq]
  exact Mor.push_le_range ..

private theorem slot_le {s : ℝ} (hs : 0 ≤ s) (i : d.Q.Vert) :
    ((d.p.emit d.z.hub (s * d.Q.highOrd d.H) (d.Q.slotBand i) d.z.x).seg d.a d.b).range ≤
      d.growing s (d.proj i) := by
  rw [growing, hd.high_ord]
  let J := mask d.lab d.high (d.proj i)
  have h : d.Q.slotBand i ≤ J := fun _ hp => ⟨hp.1, congrArg d.lab hp.2⟩
  have h' : d.W.Short J := by
    have hle : J ≤ Band.Ico (d.Q.seg i).lo (d.Q.seg i).hi := fun _ hp => hp.1
    have hp := hd.good.partition.pos i.1
    change (d.Q.seg i).lo < (d.Q.seg i).hi at hp
    apply le_trans (Band.span_mono hle)
    rw [Band.span, Band.left_Ico hp, Band.right_Ico hp]
    exact (hd.fits.fine i.1).trans (by show (1 : ℝ) / 16 ≤ 1 / 10; norm_num)
  apply le_trans (hd.slot_ray h h' (mul_nonneg hs (zero_le_one.trans hd.fits.ord_min)))
  apply Mor.pull_mono
  unfold vertex row
  exact Finset.le_sup_of_le (Finset.mem_univ d.v) le_rfl

theorem point_le_U (i) : d.point i ≤ d.U (d.proj i) := by
  have h := hd.slot_le zero_le_one i
  rw [one_mul, growing_one] at h
  exact h

theorem joint_le_growing {s} (hs : 0 ≤ s) :
    d.joint s ≤ Finset.univ.sup (d.growing s) :=
  Finset.sup_le (fun i _ => (hd.slot_le hs i).trans (Finset.le_sup (Finset.mem_univ _)))

theorem growingSquare (g) :
    GrowingSquare d.D d.W d.lab d.R d.z.x d.floor d.taps d.deep (d.low g) d.high d.error := by
  have hv : d.R.vol = d.H := scale_vol ..
  have he : d.error = d.R.ε * d.R.vol + d.δ := by rw [hv]; rfl
  rw [he]
  refine hd.engine.sparse hd.ok.width (d.r.degree_baseFloor d.v)
    (hd.low_scale g) hd.high_scale (hd.low_regular g)
    (quality_basin d.h₀ g hd.T0.le) (hd.high_fits.quality hd.T0.le hd.high_good)
    (hd.strong g)
    hd.affordable_taps (hd.covers_taps g) hd.affordable_deep (hd.covers_deep g) ?_
  rw [hv, ← hd.read_pull_sb, hd.read_pull_sup]
  change _ ≤ d.ℓ.sb (Finset.univ.sup d.U)
  rw [← d.growing_one]
  apply le_trans _ (d.ℓ.sb_mono (hd.joint_le_growing zero_le_one))
  simpa only [one_mul] using hd.len_joint (s := 1) ⟨zero_le_one, le_rfl⟩

end Valid
end OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill
