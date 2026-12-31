module

public import OAI.Tactic.SAT.Check.Local

/-! # Reason and dependency connections -/

@[expose] public section
namespace OAI.Tactic.SAT.Check

open SIMD

namespace Engine

variable {e : Engine}

private theorem record_eq (x : e.Cell) :
    e.record.read x.mark = ((x.producer, e.time.read x.i), x.result) := by
  rw [record, Vec.read_fwd x.mark_lt, Cell.mark, e.perm.src_dst x.lt,
    Vec.read_pair x.lt, Vec.read_pair x.lt]
  rfl

namespace Pass

variable (h : e.Pass)
include h

/-- Each non-bottom consumer can be matched to an earlier producer:
trace predecessors in mark layout. -/
theorem depends (x : e.Cell) (hc : ¬ x.producer) (hb : ¬ x.result.1) :
    ∃ z : e.Cell, z.tgt = x.tgt ∧ z.result = x.result ∧ z.stamp < x.stamp ∧ z.producer := by
  induction x using (measure Cell.mark).wf.induction with
  | h x ih =>
    have hm := h.marks
    unfold checkMarks at hm
    dsimp only at hm
    have hi := x.mark_lt
    have := Vec.of_all hm hi
    simp only [Vec.read_imp hi, Vec.read_not hi, Vec.read_or, Vec.read_and,
      Vec.read_eq hi, Vec.read_ult hi, Vec.read_fst hi, Vec.read_snd hi,
      record_eq] at this
    obtain ⟨hstart, hpair⟩ := this (not_or.mpr ⟨hc, hb⟩)
    obtain ⟨hpos, ht⟩ := (h.markSeg.not_start hi).mp hstart
    obtain ⟨y, hy⟩ := Cell.exists_mark (show x.mark-1 < e.w.n by omega)
    rw [← hy, ← Cell.tgt, ← Cell.tgt] at ht
    rw [Vec.read_prev hpos, ← hy, record_eq] at hpair
    dsimp only at hpair
    obtain ⟨hr, he⟩ := hpair
    by_cases hp : y.producer
    · exact ⟨y, ht, hr.symm,
        BitVec.lt_def.mp (he.resolve_right (fun h => h.1 hp)), hp⟩
    · have htme : y.stamp ≤ x.stamp :=
        he.elim (fun h => Nat.le_of_lt (BitVec.lt_def.mp h))
          (fun h => Nat.le_of_eq (congrArg BitVec.toNat h.2))
      obtain ⟨z, ht', hr', he', hp'⟩ :=
        ih y (show y.mark < x.mark by omega) hp (hr ▸ hb)
      exact ⟨z, ht'.trans ht, hr'.trans hr.symm, Nat.lt_of_lt_of_le he' htme, hp'⟩

/-! ## Connections between adjacent positions of a reason -/

private def Neighbor (x y : e.Cell) : Prop :=
  x.pos + 1 = y.pos ∧ x.after = y.before ∧ x.tgt = y.tgt ∧ x.stamp = y.stamp

private theorem edge_count : e.hasNext.count = e.hasPrev.count := by
  have := h.adj
  simp only [checkAdjacent, Bool.and_eq_true, Nat.beq_eq] at this
  exact this.1

/-- Cells matched by rank after filtering are neighbors. -/
private theorem neighbor {x y : e.Cell}
    (hx : e.hasNext.read x.i) (hy : e.hasPrev.read y.i)
    (hr : e.hasNext.rank x.i = e.hasPrev.rank y.i) :
    Neighbor x y := by
  let m := e.hasNext.count
  let edges := (e.label e.after).keep e.hasNext m
  have right_lt {i} (hi : i < e.w.n) (hp : e.hasPrev.read i) :
      e.hasPrev.rank i < m := by
    unfold m
    rw [h.edge_count]
    exact Vec.rank_lt hi hp
  have left {i} (hi : i < e.w.n) (hp : e.hasNext.read i) :
      edges.read (e.hasNext.rank i) = (e.label e.after).read i :=
    Vec.read_keep hi hp (Vec.rank_lt hi hp)
  have right {i} (hi : i < e.w.n) (hp : e.hasPrev.read i) :
      edges.read (e.hasPrev.rank i) = (e.label e.before).read i := by
    have := h.adj
    simp only [checkAdjacent, Bool.and_eq_true] at this
    exact (Vec.read_match this.2 (right_lt hi hp)).trans
      (Vec.read_keep hi hp (right_lt hi hp))

  -- The first bit in the label ensures run boundaries agree.
  -- Thus we have the *same* filtered segmentation from both sides.
  have L : Vec.Selection e.runs e.d.starts.ends.not e.hasNext edges.fst.fst :=
    { seg := h.runSeg
      count := rfl
      mem := fun hi => Bool.eq_iff_iff.mp (h.hasNext_read ⟨_, hi⟩)
      keep := fun hi hp => by
        have hk : _ < m := Vec.rank_lt hi hp
        rw [Vec.read_fst hk, Vec.read_fst hk, left hi hp, label,
          Vec.read_pair hi, Vec.read_pair hi] }
  have R : Vec.Selection e.runs e.d.starts.not e.hasPrev edges.fst.fst :=
    { seg := h.runSeg
      count := h.edge_count.symm
      mem := fun hi => Bool.eq_iff_iff.mp (h.hasPrev_read ⟨_, hi⟩)
      keep := fun hi hp => by
        have hk := right_lt hi hp
        rw [Vec.read_fst hk, Vec.read_fst hk, right hi hp, label,
          Vec.read_pair hi, Vec.read_pair hi] }
  have hg := L.group x.lt hx
  rw [hr, R.group y.lt hy] at hg
  have hadj := Vec.adjacent_of_rank h.shape (h.pos_lt x)
    ((L.mem x.lt).mp hx) ((R.mem y.lt).mp hy) hg.symm

  -- Labels agree at these cells.
  have he : (e.label e.after).read x.i = (e.label e.before).read y.i := by
    rw [← left x.lt hx, ← right y.lt hy, hr]
  simp only [label, Vec.read_pair x.lt, Vec.read_pair y.lt, Prod.mk.injEq] at he
  obtain ⟨⟨_, hs⟩, ht, ht'⟩ := he
  exact ⟨hadj, hs, by rw [← h.targetId_nat, ht, h.targetId_nat],
    congrArg BitVec.toNat ht'⟩

private theorem next (x : e.Cell) (hx : ¬ e.d.starts.ends.read x.pos) :
    ∃ y, Neighbor x y := by
  have hp : e.hasNext.read x.i := by
    rw [h.hasNext_read, Vec.read_not (h.pos_lt x)]
    exact hx
  have := Vec.rank_lt x.lt hp
  rw [h.edge_count] at this
  obtain ⟨j, hj, hy, hr⟩ := Vec.rank_surj this
  exact ⟨⟨j, hj⟩, h.neighbor hp hy hr.symm⟩

private theorem prev (x : e.Cell) (hx : ¬ e.d.starts.read x.pos) :
    ∃ y, Neighbor y x := by
  have hp : e.hasPrev.read x.i := by
    rw [h.hasPrev_read, Vec.read_not (h.pos_lt x)]
    exact hx
  have := Vec.rank_lt x.lt hp
  rw [← h.edge_count] at this
  obtain ⟨j, hj, hy, hr⟩ := Vec.rank_surj this
  exact ⟨⟨j, hj⟩, h.neighbor hy hp hr⟩

private theorem forward {i : Nat} (hi : i < e.d.rows)
    (x : e.Cell) (hg : e.d.starts.group i = e.d.starts.group x.pos)
    (ha : x.after) (hlt : x.pos < i) :
    ∃ z : e.Cell, z.pos = i ∧ z.tgt = x.tgt ∧ z.stamp = x.stamp ∧ ¬ z.event := by
  induction x using (measure (fun y : e.Cell => i-y.pos)).wf.induction with
  | h x ih =>
    have hn := (h.shape.inside hi hg.symm hlt).1
    obtain ⟨y, hp, hs, ht, ht'⟩ := h.next x hn
    rw [hs] at ha
    rw [ht, ht']
    by_cases he : y.pos = i
    · exact ⟨y, he, rfl, rfl, fun h => (y.event_iff.mp h).1 ha⟩
    · have hg' := ((h.shape.not_end (h.pos_lt x)).mp hn).2
      rw [hp] at hg'
      exact ih y (show i-y.pos < i-x.pos by omega)
        (hg.trans hg'.symm) (h.mono y ha) (by omega)

private theorem backward {i : Nat}
    (x : e.Cell) (hg : e.d.starts.group i = e.d.starts.group x.pos)
    (hb : ¬ x.before) (hlt : i < x.pos) :
    ∃ z : e.Cell, z.pos = i ∧ z.tgt = x.tgt ∧ z.stamp = x.stamp ∧ ¬ z.event := by
  induction x using (measure Cell.pos).wf.induction with
  | h x ih =>
    have hn := (h.shape.inside (h.pos_lt x) hg hlt).2
    obtain ⟨y, hp, hs, ht, ht'⟩ := h.prev x hn
    rw [← hs] at hb
    rw [← ht, ← ht']
    by_cases he : y.pos = i
    · exact ⟨y, he, rfl, rfl, fun h => hb (y.event_iff.mp h).2⟩
    · have hg' := ((h.shape.not_start (h.pos_lt x)).mp hn).2
      rw [show x.pos - 1 = y.pos by omega] at hg'
      exact ih y (show y.pos < x.pos by omega)
        (hg.trans hg'.symm) (fun ha => hb (h.mono y ha)) (by omega)

/-- From an event, visit any other position of that reason by
following neighbor connections. Since the state change is monotone,
such a cell cannot itself be an event. -/
theorem peer (x : e.Cell) (he : x.event)
    {i : Nat} (hi : i < e.d.rows) (hg : e.d.starts.group i = x.src) (hne : x.pos ≠ i) :
    ∃ y : e.Cell, y.pos = i ∧ y.tgt = x.tgt ∧ y.stamp = x.stamp ∧ ¬ y.event := by
  obtain ⟨hb, ha⟩ := x.event_iff.mp he
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · exact h.forward hi x hg ha hl
  · exact h.backward x hg hb hl

end Pass

end Engine

end OAI.Tactic.SAT.Check
