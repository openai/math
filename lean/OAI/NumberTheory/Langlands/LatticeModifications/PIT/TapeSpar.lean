module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SeaManifest
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Chest.Redock
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DialLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.TesterPort
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk

/-!
# Tape spars

A stamped batch gives a skiff; tapes give spars with uniform entries.
In empty state they match the tape itself; in extended state they
match the tape right-whiskered by the text of that state.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I : Type} {M : Machine I} {a b : Batch M.N} {p : Lamps M}

def Dial.chest {i : I} {q : Pkt (M.N i) Grade} {J : Type} [Fintype J]
    {A : J → Tokens} {X : J → M.N i} (d : Dial M i q A X) :
    Chest (M.bench i) (fun j => M.V i (A j)) X (M.wire i q) :=
  ⟨d.cable⟩

variable (x : Stamping a) (y : Stamping b)

namespace Stamping

@[instance_reducible]
def skiff : RigSkiff M where
  idx i := (a i).idx
  cargo := a.words
  ballast i j := ((a i).term j).aux
  mark := x

def running (r : Receipts M a) : Running x.skiff where
  slip := r

def Right (i) :=
  ∀ j, deg (x.skiff.cargo i j) = ((a i).term j).g

def start (i) (h : x.Right i) :
    Dial M i (a i) (x.skiff.load i ∅) (x.skiff.ballast i) where
  idx := .refl _
  pos j := Posture.blunt (by rw [RigSkiff.load,Finset.union_empty]; exact h j)

def face (P : Plate p) (r : Receipts M a) (i) (j) :=
  P.signed i (x.skiff.load i ∅ j) (r i j)

theorem price (P : Plate p) (r : Receipts M a) (i) (l : (p i).Full) :
    (x.running r).tackle.price P i =
      (x.skiff.box i ∅).carry (p i) (x.face P r i) :=
  (x.running r).price i l P

theorem board (P : Plate p) (r : Receipts M a) (i) (l : (p i).Full)
    (h : x.Right i) :
    P.claim r i = (x.start i h).chest.carry (p i) (x.face P r i) :=
  ((x.start i h).cord_cut l.bright P (r i)).symm

def Shift (i) (Z) :=
  ∀ j, ((a i).term j).g + deg Z = deg (x.skiff.load i Z j)

theorem shift (i) {C Z} (h : x.Right i) (s : x.skiff.Stowed i C)
    (d : Disjoint C Z) : x.Shift i Z := by
  intro j
  rw [s.degree d,h j]

def trail (i) (Z : I → Tokens) (h : x.Shift i (Z i)) :
    Dial M i ((a i).mul (Batch.text M Z i)) (x.skiff.load i (Z i)) (x.skiff.ballast i) where
  idx := ⟨fun j => (j,()), Prod.fst, fun _ => rfl, fun _ => rfl⟩
  pos j := Posture.trail (h j)

end Stamping

namespace Tape

variable (f : Tape M a b)

def spar : Spar x.skiff y.skiff where
  arr i Z := (x.skiff.box i Z).grid.table (y.skiff.box i Z).grid
    fun j k => ((f.val i).at j k).port _ _

theorem entry (i Z j k) :
    (f.spar x y).entry i Z j k =
      ((f.val i).at j k).port (deg (x.skiff.load i Z j)) (deg (y.skiff.load i Z k)) := by
  rw [Spar.entry,spar]
  exact Cable.cell_table ..

theorem square (i C) (hx : x.Right i) (hy : y.Right i)
    (sx : x.skiff.Stowed i C) (sy : y.skiff.Stowed i C) :
    (f.spar x y).Square i C := by
  refine Spar.square_of_script sx sy fun j k => ?_
  right
  refine ⟨_, ((f.val i).at j k).payload, ?_⟩
  intro Z d
  rw [entry]
  exact Ent.port_shift _ (x.shift i hx sx d j) (y.shift i hy sy d k)

theorem start (i) (hx : x.Right i) (hy : y.Right i) :
    Chest.Match (x.skiff.box i ∅) (y.skiff.box i ∅)
      (x.start i hx).chest (y.start i hy).chest
      ((f.spar x y).arr i ∅) (M.fire i (f.val i)) := by
  intro j k
  refine (f.entry x y i ∅ j k).trans (Eq.trans ?_
    ((x.start i hx).cell (y.start i hy) (f.val i) j k).symm)
  exact Ent.port_blunt _ ((x.start i hx).pos j).deg ((y.start i hy).pos k).deg

theorem trail (i) (Z : I → Tokens) (hx : x.Shift i (Z i)) (hy : y.Shift i (Z i)) :
    Chest.Match (x.skiff.box i (Z i)) (y.skiff.box i (Z i))
      (x.trail i Z hx).chest (y.trail i Z hy).chest
      ((f.spar x y).arr i (Z i)) (M.fire i ((f.wr (.text M Z)).val i)) := by
  intro j k
  refine (f.entry x y i (Z i) j k).trans (Eq.trans ?_
    ((x.trail i Z hx).cell (y.trail i Z hy)
      ((f.val i).wr (Batch.text M Z i)) j k).symm)
  change _ = (Posture.trail (hx j)).read (Posture.trail (hy k))
    (((f.val i).wr (Batch.text M Z i)).at (j,()) (k,()))
  rw [Mat.wr_same]
  exact Ent.port_trail _ (hx j) (hy k)

variable (P Q : Plate p) (r : Receipts M a) (t : Receipts M b)

theorem sent (i) (l : (p i).Full) (hx : x.Right i) (hy : y.Right i) :
    (p i).gap (((f.spar x y).watch p i ∅).push ((x.running r).tackle.price P i))
        ((y.running t).tackle.price Q i) =
      (p i).gap ((f.map p i).push (P.claim r i)) (Q.claim t i) := by
  rw [x.price P r i l,y.price Q t i l,x.board P r i l hx, y.board Q t i l hy]
  exact (f.start x y i hx hy).gap l _ _

theorem filled (i) (l : (p i).Full) (hx : x.Right i) (hy : y.Right i) :
    (p i).gap ((y.running t).tackle.price Q i)
        (((f.spar x y).watch p i ∅).push ((x.running r).tackle.price P i)) =
      (p i).gap (Q.claim t i) ((f.map p i).push (P.claim r i)) := by
  rw [x.price P r i l,y.price Q t i l,x.board P r i l hx, y.board Q t i l hy]
  exact (f.start x y i hx hy).gap' l _ _

end Tape

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
