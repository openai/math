module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Passage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterRise

/-!
# Reader checks

A reader verifies the edict as follows:

* It reads a passage license, through which context-supported
  tester traffic is cleared.
* It checks all issued primitives of the tester (convoys,
  rank zero, relief squares) after contexts.
* More generally, it clears and checks launches (e.g. exterior
  launches). Intended for raising.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {n : ℕ}

def Board.Live (X : Board M D n) (h : Heading D ι) :=
  ∀ v, h.Live (X.obj v).tag

def Passage.Cube (a : Passage M D) (X : Board M D n) :=
  ∀ v w (h : v ≤ w), a.pass false (X.obj v) (X.obj w) (X.map h)

namespace Reader

variable (r : Reader M D)

/-- No gap at layer k. -/
def Clear (X : Board M D n) (k : ℕ) :=
  let wire := fun v => r.obj (X.obj v)
  let f := fun v w (e : Edge v w) => r.map (X.obj v) (X.obj w) (X.map e.le)
  demand wire f (fun _ => ⊤) (fun _ => ⊥) k ≤ supply wire f (fun _ => ⊤) (fun _ => ⊥) k

def Exact (X : Board M D n) := ∀ k, r.Clear X k

variable [AddCommGroup D]

/-- Check primitives and launches. -/
structure Checks (e : Edict M D ι) : Prop where
  primitive {n : ℕ} (X : Board M D n) (x : Context M D) :
    e.program.Runs X → e.program.cube X →
    x.OK e.st → (∀ v, x.Use e.st (X.obj v).box.use) →
    (X.wl x.sheet).Live e.head → r.Exact (X.wl x.sheet)
  launch (l : Launch M D) (x : Context M D) :
    (∃ a b, l.OK e a b) →
    x.OK e.st → x.Use e.st l.all →
    (l.board.wl x.sheet).Live e.head → r.Exact (l.board.wl x.sheet)

end Reader

variable [AddCommGroup D]

/-- Passage licenses. -/
structure Passage.Valid (a : Passage M D) (e : Edict M D ι) : Prop extends a.Admits e where
  launch (l : Launch M D) (x : Context M D) :
    (∃ r b, l.OK e r b) →
    x.OK e.st → x.Use e.st l.all →
    (l.board.wl x.sheet).Live e.head → a.Cube (l.board.wl x.sheet)

/-- Verified reader. -/
structure Reader.Verified (r : Reader M D) (e : Edict M D ι) : Prop extends r.Checks e where
  via : ∃ a : Passage M D, a.Valid e ∧ a.Reads r e.st e.head

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
