module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Grid
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route.LinkGeometry

/-!
# Simultaneous meshing

A board is specified by its envelope and a finite set of marked slopes.
It prepares meshes for any intervals at once. Low intervals have two
meshes, with a grouping map between them. On high intervals we can
have the **same** mesh at translated positions.

To achieve the cut conditions, it suffices to mark the following slopes:

* ends of low and high intervals;
* when using high intervals at translated positions fitting the same
  template: instead of their actual ends, mark template ends and offsets.

Then each low mesh has all the cuts it needs for connection to any high
mesh. And each high mesh also respects the coarser low cells. In
particular, `Coherent` holds with the grouping map.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Real Finset

structure Board where
  R : ℝ
  marks : Finset ℝ

namespace Board

variable (B : Board)

def coarseCuts : Finset ℝ := grid B.R ∪ insert 0 B.marks

def highCuts : Finset ℝ :=
  B.coarseCuts ∪ (B.coarseCuts ×ˢ (logs B.R ×ˢ B.coarseCuts)).image
    fun e => e.1 - e.2.1 - e.2.2

def lowCuts : Finset ℝ :=
  B.coarseCuts ∪ (B.highCuts ×ˢ (B.coarseCuts ×ˢ logs B.R)).image
    fun e => e.1 + e.2.1 + e.2.2

theorem grid_coarse : grid B.R ⊆ B.coarseCuts := subset_union_left
theorem marks_coarse : B.marks ⊆ B.coarseCuts :=
  fun _ h => mem_union_right _ (mem_insert_of_mem h)
theorem zero_coarse : 0 ∈ B.coarseCuts :=
  mem_union_right _ (mem_insert_self _ _)
theorem coarse_low : B.coarseCuts ⊆ B.lowCuts := subset_union_left
theorem coarse_high : B.coarseCuts ⊆ B.highCuts := subset_union_left

/-- Either end of I marked for use in cuts (built-in marks suffice). -/
def Marks (I : Seg) : Prop := I.endpoints ⊆ B.coarseCuts

lemma marks_of_subset {I : Seg} (h : I.endpoints ⊆ B.marks) : B.Marks I :=
  h.trans B.marks_coarse

abbrev CoarseIx (I : Seg) := I.Index B.coarseCuts
abbrev HighIx (I : Seg) := I.Index B.highCuts
abbrev LowIx (I : Seg) := I.Index B.lowCuts

variable {L : Type*}

def coarse (Q : Side L) : Meshed L (B.CoarseIx Q.I) :=
  ⟨Q, Seg.Index.seg⟩

def low (Q : Side L) : Meshed L (B.LowIx Q.I) :=
  ⟨Q, Seg.Index.seg⟩

/-- Mesh for high side `U` with template `I` and offset `a`.
Use when `U.I = I.shift a`. -/
def highAt (U : Side L) (I : Seg) (a : ℝ) : Meshed L (B.HighIx I) :=
  ⟨U, fun i => i.seg.shift a⟩

abbrev high (U : Side L) : Meshed L (B.HighIx U.I) :=
  B.highAt U U.I 0

def group (Q : Side L) (z : (B.low Q).Vert) : (B.coarse Q).Vert :=
  (z.1.parent B.coarse_low, z.2)

variable {Q U : Side L} {I : Seg} {a : ℝ}

lemma coarse_good (hq : Q.Good) : (B.coarse Q).Good :=
  ⟨hq, Seg.Index.partition ..⟩

lemma low_good (hq : Q.Good) : (B.low Q).Good :=
  ⟨hq, Seg.Index.partition ..⟩

lemma refines (hq : Q.Good) : (B.low Q).Refines (B.coarse Q) (B.group Q) where
  good := B.low_good hq
  parent := B.coarse_good hq
  side := rfl
  le z := z.1.le_parent _
  label _ := rfl

lemma highAt_partition (he : U.I = I.shift a) :
    U.I.Partition (B.highAt U I a).cell := by
  rw [he]
  exact (Seg.Index.partition ..).shift _

lemma highAt_good (he : U.I = I.shift a) (hu : U.Good) : (B.highAt U I a).Good :=
  ⟨hu, B.highAt_partition he⟩

lemma coarse_clear {x : ℝ} (h : x ∈ B.coarseCuts) : (B.coarse Q).Clear x :=
  fun i => i.clear h

lemma low_clear {x : ℝ} (h : x ∈ B.lowCuts) : (B.low Q).Clear x :=
  fun i => i.clear h

lemma highAt_clear {x : ℝ} (h : x - a ∈ B.highCuts) : (B.highAt U I a).Clear x :=
  fun i => Seg.clear_shift.mpr (i.clear h)

lemma high_clear {x : ℝ} (h : x ∈ B.highCuts) : (B.high U).Clear x :=
  B.highAt_clear (by rwa [sub_zero])

/-! ## Cuts -/

section

variable {V : Type*} {P : Route V L}
variable (hl : ∀ v ∈ P.active, P.logP v ∈ logs B.R)
include hl

lemma cut_lowAt (hi : B.Marks I) (ha : a ∈ B.coarseCuts) :
    P.LowCut (B.low Q) (B.highAt U I a) := by
  intro v hv j s hs
  have ht : s - a ∈ B.highCuts := by
    rcases mem_union.mp (j.ends (Seg.endpoint_shift.mp hs)) with h|h
    · exact B.coarse_high (hi h)
    · exact h
  refine B.low_clear (mem_union_right _ (mem_image.mpr ⟨(s - a, a, P.logP v), ?_, ?_⟩))
  · exact mem_product.mpr ⟨ht, mem_product.mpr ⟨ha, hl v hv⟩⟩
  · exact congrArg (· + P.logP v) (sub_add_cancel s a)

/-- High honors all coarse cuts. -/
lemma high_clear_back (ha : a ∈ B.coarseCuts) {v} (hv : v ∈ P.active) {s : ℝ}
    (hs : s ∈ B.coarseCuts) : (B.highAt U I a).Clear (s - P.logP v) :=
  B.highAt_clear (mem_union_right _ (mem_image.mpr ⟨(s, P.logP v, a),
    mem_product.mpr ⟨hs, mem_product.mpr ⟨hl v hv, ha⟩⟩, rfl⟩))

lemma cut_backAt (hq : B.Marks Q.I) (ha : a ∈ B.coarseCuts) :
    P.BackCut (B.coarse Q) (B.highAt U I a) where
  high _ hv _ hs := B.high_clear_back hl ha hv (hq hs)
  clear _ hv i _ hs :=
    B.high_clear_back hl ha hv ((mem_union.mp (i.ends hs)).elim (fun h => hq h) id)

lemma cut_low (hu : B.Marks U.I) : P.LowCut (B.low Q) (B.high U) :=
  B.cut_lowAt hl hu B.zero_coarse

lemma cut_back (hq : B.Marks Q.I) : P.BackCut (B.coarse Q) (B.high U) :=
  B.cut_backAt hl hq B.zero_coarse

end

/-! ## Quality -/

/-- The board is controlled at cost parameter `S`. All meshes will
have at most `exp (5*S)` cells. -/
structure Controlled (S : ℝ) : Prop where
  large : 1 ≤ B.R
  scale : 10 * B.R ≤ S
  count : Count B.marks S

/-- Standard cost ensuring `Quality` at `R`. -/
abbrev Modest : Prop := B.Controlled (20 * B.R)

namespace Controlled

variable {B} {S : ℝ} (h : B.Controlled S)
include h

lemma ten : 10 ≤ S := by linarith only [h.scale, h.large]

lemma coarseCuts : Count B.coarseCuts (S + 2) := by
  refine (count_grid h.large).union (h.count.insert (by linarith only [h.ten]) _) ?_ ?_
  · linarith only [h.scale, h.large]
  · linarith

lemma highCuts : Count B.highCuts (3 * S) := by
  refine h.coarseCuts.union
    ((h.coarseCuts.product ((count_logs h.large).product h.coarseCuts)).image _) ?_ ?_
  · linarith only [h.ten]
  · linarith only [h.ten, h.scale]

lemma lowCuts : Count B.lowCuts (5 * S - 1) := by
  refine h.coarseCuts.union
    ((h.highCuts.product (h.coarseCuts.product (count_logs h.large))).image _) ?_ ?_
  · linarith only [h.ten]
  · linarith only [h.ten, h.scale]

variable {r : ℝ}

lemma coarse (hr : S ≤ 20 * r) (lo : -B.R ≤ Q.I.lo) (hi : Q.I.hi ≤ B.R) :
    (B.coarse Q).Quality r (exp (-4 * B.R)) where
  partition := Seg.Index.partition ..
  fine i := i.fine h.large B.grid_coarse
    (by linarith only [lo, h.large]) (by linarith only [hi, h.large])
  count := by
    rw [Seg.Index.card]
    exact (h.coarseCuts.cells (by linarith only [h.ten]) _).mono (by linarith only [hr, h.ten])

lemma low (hr : S ≤ 20 * r) (lo : -B.R ≤ Q.I.lo) (hi : Q.I.hi ≤ B.R) :
    (B.low Q).Quality r (exp (-4 * B.R)) where
  partition := Seg.Index.partition ..
  fine i := i.fine h.large (B.grid_coarse.trans B.coarse_low)
    (by linarith only [lo, h.large]) (by linarith only [hi, h.large])
  count := by
    rw [Seg.Index.card]
    exact (h.lowCuts.cells (by linarith only [h.ten]) _).mono (by linarith only [hr])

lemma highAt (hr : S ≤ 20 * r) (he : U.I = I.shift a)
    (lo : -(2 * B.R) ≤ I.lo) (hi : I.hi ≤ 2 * B.R) :
    (B.highAt U I a).Quality r (exp (-4 * B.R)) where
  partition := B.highAt_partition he
  fine i := by
    change (i.seg.shift a).span ≤ _
    rw [Seg.span_shift]
    exact i.fine h.large (B.grid_coarse.trans B.coarse_high) lo hi
  count := by
    rw [Seg.Index.card]
    exact (h.highCuts.cells (by linarith only [h.ten]) _).mono (by linarith only [hr, h.ten])

lemma high (hr : S ≤ 20 * r) (lo : -B.R ≤ U.I.lo) (hi : U.I.hi ≤ B.R) :
    (B.high U).Quality r (exp (-4 * B.R)) :=
  h.highAt hr U.I.shift_zero.symm
    (by linarith only [lo, h.large]) (by linarith only [hi, h.large])

end Controlled

end Board

lemma Route.Ranged.mem_logs {V L : Type*} [Fintype V] {P : Route V L}
    (h : P.Ranged) : ∀ v ∈ P.active, P.logP v ∈ logs P.R :=
  fun v hv => Incidence.mem_logs (h.logP_integer v hv) (h.logP_le v hv)

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
