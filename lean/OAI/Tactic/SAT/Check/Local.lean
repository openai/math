module

public import OAI.Tactic.SAT.Check.Engine
public import OAI.Tactic.SAT.Check.RUP

/-! # Pointwise meaning of the engine checks -/

@[expose] public section
namespace OAI.Tactic.SAT.Check

open SIMD

namespace Engine

/-- Cell, indexed by position in reason layout. -/
structure Cell (e : Engine) where
  i : Nat
  lt : i < e.w.n

variable {e : Engine}

namespace Cell

variable (x : e.Cell)

/-- Database position. -/
def pos := e.runs.group x.i

/-- Clause used. -/
def src := e.d.starts.group x.pos

/-- Index in mark layout. -/
def mark := e.perm.dst x.i

/-- Target being proven. -/
def tgt := e.marks.group x.mark

def stamp := (e.time.read x.i).toNat
def before := e.before.read x.i
def after := e.after.read x.i
def event := e.event.read x.i
def alarm := e.alarm.read x.i
def pivot := e.pivot.read x.i
def producer := e.producer.read x.i
def result := e.result.read x.i

theorem event_iff : x.event ↔ (¬ x.before) ∧ x.after := by
  rw [event, Engine.event, Vec.read_and, Vec.read_not x.lt]
  rfl

theorem pivot_iff : x.pivot ↔ x.event ∧ ¬ x.alarm := by
  rw [pivot, Engine.pivot, Vec.read_and, Vec.read_not x.lt]
  rfl

theorem mark_lt : x.mark < e.w.n := e.perm.dst_lt x.lt

theorem exists_mark {i : Nat} (hi : i < e.w.n) : ∃ y : e.Cell, y.mark = i :=
  ⟨⟨_, e.perm.src_lt hi⟩, e.perm.dst_src hi⟩

end Cell

/-- Hypotheses for engine soundness, unpacking the top-level checks. -/
structure Pass (e : Engine) : Prop where
  wf : e.c.WF
  shape : e.d.Shape
  le : e.targets ≤ e.d.size
  ordinary : ∀ u, u < e.targets → ¬ (e.d.desc.read u).2
  markSeg : e.marks.Seg e.targets
  runSeg : e.runs.Seg e.d.rows
  hmono : (e.before.imp e.after).all
  halarm : (e.alarm.imp e.event).all
  havail : (e.event.imp e.available).all
  hgoal : ((e.event.and e.clause.snd.snd).imp (e.alarm.and e.targetFree)).all
  hseed : ((e.seed.and e.targetFree).imp (e.atom.fst.or (e.atom.snd.bit 1).not)).all
  adj : e.checkAdjacent
  marks : e.checkMarks

theorem pass (hc : e.c.WF) (hd : e.d.Shape) (ht : e.targets ≤ e.d.size)
    (h : e.check) : e.Pass := by
  simp only [check, checkLocal, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ho, hm⟩, hr⟩, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩, ha⟩, hp⟩ := h
  refine ⟨hc, hd, ht, ?_, Vec.of_checkSeg hm, Vec.of_checkSeg hr,
    h1, h2, h3, h4, h5, ha, hp⟩
  intro u hu hg
  have hlt := Nat.lt_of_lt_of_le hu ht
  have := Vec.of_all ho hlt
  rw [Vec.read_not hlt, Vec.read_and, targetMask,
    Vec.read_initial, Vec.read_snd hlt] at this
  exact this ⟨hu, hg⟩

namespace Pass

variable (h : e.Pass) (x : e.Cell)
include h

theorem pos_lt : x.pos < e.d.rows := h.runSeg.lt x.lt

private theorem src_lt : x.src < e.d.size := h.shape.lt (h.pos_lt x)

theorem tgt_lt : x.tgt < e.targets := h.markSeg.lt x.mark_lt

private theorem position_read : e.position.read x.i =
    ((e.d.starts.not.read x.pos, e.d.starts.ends.not.read x.pos), e.d.atoms.read x.pos) := by
  rw [position, Vec.read_expand h.runSeg x.lt]
  rw [← Cell.pos, Vec.read_pair (h.pos_lt x), Vec.read_pair (h.pos_lt x)]

theorem hasPrev_read : e.hasPrev.read x.i = e.d.starts.not.read x.pos := by
  rw [hasPrev, Vec.read_fst x.lt, Vec.read_fst x.lt, h.position_read]

theorem hasNext_read : e.hasNext.read x.i = e.d.starts.ends.not.read x.pos := by
  rw [hasNext, Vec.read_snd x.lt, Vec.read_fst x.lt, h.position_read]

private theorem atom_read : e.atom.read x.i = e.d.atoms.read x.pos := by
  rw [atom, Vec.read_snd x.lt, h.position_read]

private theorem clause_read : e.clause.read x.i =
    ((e.targetMask.not.read x.src, e.ids.read x.src), e.d.desc.read x.src) := by
  rw [clause, Vec.read_expand (h.runSeg.compose h.shape) x.lt,
    Vec.group_compose h.runSeg x.lt, ← Cell.pos, ← Cell.src,
    Vec.read_pair (h.src_lt x), Vec.read_pair (h.src_lt x)]

private theorem target_read : e.target.read x.i =
    (e.marks.ends.read x.mark,
     (e.free.read x.tgt, e.ids.read x.tgt), (e.d.desc.read x.tgt).1) := by
  have ht := h.tgt_lt x
  have ht' := Nat.lt_of_lt_of_le ht h.le
  unfold target
  dsimp only
  rw [Vec.read_rev x.lt, ← Cell.mark, Vec.read_pair x.mark_lt,
    Vec.read_expand h.markSeg x.mark_lt, ← Cell.tgt, Vec.read_pair ht,
    Vec.read_pair ht, Vec.read_resize ht ht', Vec.read_resize ht ht',
    Vec.read_fst ht']

private theorem free_read : e.targetFree.read x.i = e.free.read x.tgt := by
  rw [targetFree, Vec.read_fst x.lt, Vec.read_fst x.lt, Vec.read_snd x.lt,
    h.target_read]

private theorem id_read {u : Nat} (hu : u < e.targets) :
    (e.ids.read u).toNat = u := by
  rw [ids, Vec.read_iota (Nat.lt_of_lt_of_le hu h.le), BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hu (Vertical.le_pow_depth _))

theorem targetId_nat : (e.targetId.read x.i).toNat = x.tgt := by
  rw [targetId, Vec.read_snd x.lt, Vec.read_fst x.lt, Vec.read_snd x.lt, h.target_read]
  exact h.id_read (h.tgt_lt x)

private theorem external :
    e.targetMask.not.read x.src ↔ e.targets ≤ x.src := by
  rw [Vec.read_not (h.src_lt x), targetMask, Vec.read_initial, Nat.not_lt]

/-! ## Local constraints on cells -/

theorem result_eq :
    x.result = if x.pivot then negateAtom (e.d.atoms.read x.pos)
      else e.d.atoms.read x.pos := by
  rw [Cell.result, result, Vec.read_pair x.lt, Vec.read_toggle x.lt,
    Vec.read_fst x.lt, Vec.read_snd x.lt, h.atom_read, ← Cell.pivot]
  split <;> rfl

theorem mono : x.before → x.after :=
  (Vec.read_imp x.lt).mp (Vec.of_all h.hmono x.lt)

theorem alarm_exists {u : Nat} (hu : u < e.targets) :
    ∃ y : e.Cell, y.tgt = u ∧ y.event ∧ y.alarm := by
  obtain ⟨i, hi, hg, he⟩ := h.markSeg.end_exists hu
  obtain ⟨y, rfl⟩ := Cell.exists_mark hi
  have ha : y.alarm := by
    rw [Cell.alarm, alarm, Vec.read_fst y.lt, h.target_read]
    exact he
  exact ⟨y, hg, (Vec.read_imp y.lt).mp (Vec.of_all h.halarm y.lt) ha, ha⟩

theorem goal (he : x.event) (hg : (e.d.desc.read x.src).2) :
    x.alarm ∧ e.free.read x.tgt := by
  have := Vec.of_all h.hgoal x.lt
  rw [Vec.read_imp x.lt, Vec.read_and, Vec.read_snd x.lt, Vec.read_snd x.lt,
    h.clause_read, Vec.read_and, h.free_read] at this
  exact this ⟨he, hg⟩

theorem source (he : x.event) : Available e.d e.targets x.tgt x.src := by
  have := (Vec.read_imp x.lt).mp (Vec.of_all h.havail x.lt) he
  simp only [available, Vec.read_and, Vec.read_or, Vec.read_ult x.lt,
    Vec.read_ule x.lt, targetRange, Vec.read_fst x.lt, Vec.read_snd x.lt,
    h.clause_read, h.target_read, h.external] at this
  obtain ⟨hid, hlo, hhi⟩ := this
  refine ⟨h.src_lt x, ?_, ?_⟩
  · by_cases hs : e.targets ≤ x.src
    · exact .inl hs
    · have := BitVec.lt_def.mp (hid.resolve_left hs)
      rw [h.targetId_nat, h.id_read (Nat.lt_of_not_ge hs)] at this
      exact .inr this
  · intro k hk
    exact ⟨BitVec.le_trans (Config.decode_mono h.wf hlo) hk.1,
      BitVec.le_trans hk.2 (Config.decode_mono h.wf hhi)⟩

theorem is_seed (hn : ¬ x.pivot) (hp : x.producer) :
    x.src = x.tgt ∧
      (e.free.read x.tgt →
        (e.d.atoms.read x.pos).1 ∨ ¬ (e.d.atoms.read x.pos).2.getLsbD 1) := by
  rw [Cell.producer, producer, Vec.read_or] at hp
  have hs := hp.resolve_right hn
  constructor
  · simp only [seed, Vec.read_and, Vec.read_not x.lt, Vec.read_eq x.lt,
      Vec.read_fst x.lt, Vec.read_snd x.lt, h.clause_read, h.external] at hs
    obtain ⟨he, hi⟩ := hs
    rw [← h.id_read (Nat.lt_of_not_ge he), hi, h.targetId_nat]
  · intro hf
    have := Vec.of_all h.hseed x.lt
    rw [Vec.read_imp x.lt, Vec.read_and, h.free_read, Vec.read_or,
      Vec.read_not x.lt, Vec.read_bit x.lt, Vec.read_fst x.lt, Vec.read_snd x.lt,
      h.atom_read] at this
    exact this ⟨hs, hf⟩

end Pass

end Engine

end OAI.Tactic.SAT.Check
