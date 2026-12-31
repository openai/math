module

public import OAI.Tactic.SAT.Check.DB

/-! # Derivation checker -/

@[expose] public section
namespace OAI.Tactic.SAT.Check

open SIMD

/-!
The checker proves clauses 0 through `targets - 1` of a database `d`, assuming the other
clauses valid. The witness describes each position in each cited clause.

The checker uses packed vectors to run the checks in
parallel across all cells. Here, vectors are indexed in
**reason layout** unless specified otherwise.
-/

structure Witness where
  n : Nat
  free : Nat
  benes : List Nat
  marks : Nat
  runs : Nat
  before : Nat
  after : Nat
  timeWidth : Nat
  time : Nat

structure Engine where
  c : Config
  d : DB c
  targets : Nat
  w : Witness

namespace Engine

variable (e : Engine)

abbrev Cells (α : Type) := Vec e.w.n α

abbrev Id := BitVec (Vertical.depth e.targets)
abbrev Time := BitVec e.w.timeWidth

/-- Source clause ID width can be short: only discriminate targets
(external flag for all other clauses). -/
def ids : Vec e.d.size e.Id := .iota e.d.size _

def free : Mask e.targets := ⟨e.w.free⟩
def perm := Vertical.benes e.w.n e.w.benes
def marks : e.Cells Bool := ⟨e.w.marks⟩ -- mark layout
def runs : e.Cells Bool := ⟨e.w.runs⟩
def before : e.Cells Bool := ⟨e.w.before⟩
def after : e.Cells Bool := ⟨e.w.after⟩
def time : e.Cells e.Time := ⟨e.w.time⟩

def targetMask : Mask e.d.size := .initial _ e.targets

/-- Per source clause info, expanded to cells by composing
the cell-to-position and position-to-clause segmentations.
First bool is "external". -/
def clause : e.Cells ((Bool × e.Id) × Desc e.c) :=
  ((e.targetMask.not.pair e.ids).pair e.d.desc).expand
    (e.runs.compose e.d.starts)

/-- Per source position: flags for previous/next position in same clause,
and atom. -/
def position : e.Cells ((Bool × Bool) × Atom e.c) :=
  ((e.d.starts.not.pair e.d.starts.ends.not).pair e.d.atoms).expand e.runs

def hasPrev := e.position.fst.fst
def hasNext := e.position.fst.snd
def atom := e.position.snd

/-- Target data for cells. The alarm flag designates a cell
of the conflict reason (last cell in mark layout). -/
def target : e.Cells (Bool × ((Bool × e.Id) × Range e.c)) :=
  let i := e.ids.resize e.targets
  let r := e.d.desc.fst.resize e.targets
  let info := ((e.free.pair i).pair r).expand e.marks
  (e.marks.ends.pair info).rev e.perm

def alarm := e.target.fst
def targetFree := e.target.snd.fst.fst
def targetId := e.target.snd.fst.snd
def targetRange := e.target.snd.snd

/-- Seed assumptions (for denying a target) are the only allowed
uses of a target as source for itself. -/
def seed := e.clause.fst.fst.not.and (e.clause.fst.snd.eq e.targetId)

/-- State changes from false to true. -/
def event := e.before.not.and e.after

def pivot := e.event.and e.alarm.not

def producer := e.seed.or e.pivot

/-- Literal (or bottom) produced or consumed by the cell:
a production asserts it false, a consumption needs that. -/
def result : e.Cells (Atom e.c) :=
  e.atom.fst.pair (e.atom.snd.toggle e.pivot)

/-- Clause is available for use in this proof. -/
def available :=
  let idOK := e.clause.fst.fst.or (e.clause.fst.snd.ult e.targetId)
  let range := e.clause.snd.fst
  let loOK := range.fst.ule e.targetRange.fst
  let hiOK := e.targetRange.snd.ule range.snd
  idOK.and (loOK.and hiOK)

def checkLocal : Bool :=
  (e.before.imp e.after).all &&
  (e.alarm.imp e.event).all &&
  (e.event.imp e.available).all &&
  ((e.event.and e.clause.snd.snd).imp (e.alarm.and e.targetFree)).all &&
  ((e.seed.and e.targetFree).imp (e.atom.fst.or (e.atom.snd.bit 1).not)).all

/-- Label that matches up adjacent positions of a reason. -/
def label (state : e.Cells Bool) :=
  (e.runs.pair state).pair (e.targetId.pair e.time)

/-- Verify that after filtering to non-last positions vs. non-first positions,
cell sequences have the same labels (using after/before state respectively).
Since labels include the starts marker of each run of cells at the
same position, matched cells must be from adjacent positions. -/
def checkAdjacent : Bool :=
  let m := e.hasNext.count
  Nat.beq m e.hasPrev.count &&
  ((e.label e.after).keep e.hasNext m).matchesVec
    ((e.label e.before).keep e.hasPrev m)

/-- Result metadata in mark layout. -/
def record : e.Cells ((Bool × e.Time) × Atom e.c) :=
  ((e.producer.pair e.time).pair e.result).fwd e.perm

/-- Require each non-bottom consumer to have a predecessor in the
segment, with the same result and nondecreasing timestamp
(strict if predecessor a producer). -/
def checkMarks : Bool :=
  let prev := e.record.prev
  let consumer := (e.record.fst.fst.or e.record.snd.fst).not
  let same := e.record.snd.eq prev.snd
  let t := e.record.fst.snd
  let p := prev.fst.snd
  let earlier := (p.ult t).or (prev.fst.fst.not.and (p.eq t))
  (consumer.imp (e.marks.not.and (same.and earlier))).all

def check : Bool :=
  (e.targetMask.and e.d.desc.snd).not.all &&
  e.marks.checkSeg e.targets &&
  e.runs.checkSeg e.d.rows &&
  e.checkLocal &&
  e.checkAdjacent &&
  e.checkMarks

end Engine

end OAI.Tactic.SAT.Check
