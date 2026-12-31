module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Voyage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Control
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader.Page

/-!
# Alternate course of declarations

A cube predicate on boards (generally a restricted collection
of tiles), used to define a tester with possibly fewer relations.
Notions:

* standard seeds: rank and one-dimensional convoy pulses;
* basics on the course: seeds and whiskerable declarations;
* course routes: climbs via course launches — launches whose
  convoy variant has been declared;
* examination of the course by a reader: acyclicity on course
  cubes where covered.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Cube _root_.CategoryTheory DG

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable (e : Edict M D ι)

/-- Canonical packet of a term. -/
@[instance_reducible]
def Term.pack (s : Term I D) (h : e.program.ok (s.sheet M)) : e.Packet :=
  ⟨_,h⟩

/-- Convoy piped through the unit, one copy of this launch. -/
@[instance_reducible]
def Launch.convoy (l : Launch M D) : Convoy M D l.n :=
  ⟨1, l.fee, fun i _ => l.q i⟩

structure Course (_ : Edict M D ι) where
  declares : {n : ℕ} → Board M D n → Prop

namespace Course

@[instance_reducible]
def full : Course e := ⟨e.program.Tile⟩

variable {e} (c : Course e)

/-- Tester formed with these declarations (full: original tester). -/
@[instance_reducible]
def test : Test ι :=
  { e.program.test with
    rel Y := ∃ (n : ℕ) (X : Board M D n) (g : e.program.Runs X), c.declares X ∧ Y = tot g.cube }

theorem test_full : (full e).test = e.program.test := rfl

structure Stable : Prop where
  tile {n : ℕ} (X : Board M D n) : c.declares X → e.program.Tile X
  wl {n : ℕ} (X : Board M D n) (p) :
    c.declares X → e.program.Runs X →
    e.program.ok p → e.program.Runs (X.wl p) → c.declares (X.wl p)

/-- Basic declarations for rank and column reversal. -/
structure Basics (flat : Prop) : Prop extends c.Stable where
  zero (X : Board M D 0) :
    rank M e.st.U (X.obj ⊥).box = 0 → e.program.Runs X → c.declares X
  pulse (a : Convoy M D 1) :
    e.loom.Candidate a → e.Even flat a.fee → e.program.Runs a.board → c.declares a.board

theorem basics_full (flat) : Basics (full e) flat where
  tile _ := id
  wl _ _ d r h _ := .wl r h d
  zero _ z r := .root r (.inl ⟨rfl,z⟩)
  pulse _ h _ r := .root r (.inr (.inl ⟨_, h, rfl⟩))

def invites (l : Launch M D) := c.declares l.convoy.board

variable (h : Heading D ι) (t : Stamp M)

/-- Climbing course, via fresh launches whose convoy is in the course. -/
structure Route : Prop extends c.Stable where
  normal : t.Normal e.st
  climbs : Voyage.Climbs e h t c.invites

/-- Has a route (needed for resolution). -/
def Rising :=
  ∃ (h : Heading D ι) (t : Stamp M), c.Route h t

variable (r : Reader M D)

/-- Board successfully tested by this reader. -/
def Checks (e : Edict M D ι) (h : Heading D ι) (t : Stamp M)
    (r : Reader M D) {n} (X : Board M D n) :=
  ∀ x : Context M D, x.stamp = t → x.OK e.st →
    (∀ v, x.Use e.st (X.obj v).box.use) →
    (X.wl x.sheet).Live h → r.Exact (X.wl x.sheet)

/-- Reduced course for voyage: all tested running tiles. -/
@[instance_reducible]
def reduced (e : Edict M D ι) (h : Heading D ι) (t : Stamp M)
    (r : Reader M D) : Course e :=
  ⟨fun X => e.program.Runs X ∧ e.program.Tile X ∧ Checks e h t r X⟩

structure Exam : Prop extends c.Route h t where
  proper {x : Context M D} : x.stamp = t → x.OK e.st → r.Proper e x (x.domain e h)
  via : ∃ a : Passage M D, a.Permission e h t ∧ a.Reads r e.st h
  checks {n} (X : Board M D n) : c.declares X → e.program.Runs X → Checks e h t r X

variable {c h t r}

/-- Operate on a course tester. -/
@[instance_reducible]
def Exam.page (a : c.Exam h t r) (x : Context M D)
    (m : x.stamp = t) (b : x.OK e.st) : c.test.Reading r.heart.C :=
  let p := Reader.page (a.proper m b)
  { dom := p.dom, eval := p.eval, add := p.add }

end Course

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
