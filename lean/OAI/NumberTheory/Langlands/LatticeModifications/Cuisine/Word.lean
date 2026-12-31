module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Movement
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Swarm

/-!
# Word steps

We work with motion assays on *words*, before asking for cubical
assays on packets with arbitrary context. Each vertex is a single
word with auxiliary consisting of a spectator and the rank-one
stepping pedestal. Steps act on the pedestal. Between any two words
these yield tape arrows via the active system. For compatible
words and licensing moves these form the cubical tests for renewal.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open Cube PIT Supply
open scoped Ac

variable {I : Type} {M : Machine I}

/-- One word with spectator `E` and pedestal `P`. -/
abbrev ticket (A : I → Tokens) (E P : Battery M) : Batch M.N :=
  Batch.word A fun i => E i ⊗ₒ P i

section Annual

variable {B : Bench}

abbrev checkword (A : Tokens) (E P : B.N) : Pkt B.N Grade :=
  .atom (deg A) (E ⊗ₒ P)

def stepCar {Y : Tokens} {P : B.N} (r : Graded B.N Grade)
    (f : Mor P (r.v (deg Y) ⊗ₒ P)) : Car r B.A (deg Y) P P :=
  Car.mk (B.F.map f ≫ₐ B.F.map (tBraid _ _).hom)

open Classical in
/-- Raw step arrow after prepending spectator.
If the grade increment is wrong uses zero. -/
def rawEdge {Y : Tokens} {P : B.N} (r : Graded B.N Grade)
    (f : Mor P (r.v (deg Y) ⊗ₒ P)) (A A' : Tokens) (E : B.N) :
    Mat r B.A (checkword A E P) (checkword A' E P) :=
  fun _ _ =>
    if h : deg Y = deg A' - deg A then
      ((stepCar r f).whiskL E).regrade h
    else 0

end Annual

def strideEdge {Y : I → Tokens} {P : Battery M} (f : StepOp Y P)
    (A B : I → Tokens) (E : Battery M) : Tape M (ticket A E P) (ticket B E P) :=
  fun i => rawEdge (M.R i) (Y := Y i) (P := P i) (f.val i) (A i) (B i) (E i)

variable {n : ℕ}

/-- Cubical diagram of tapes: edges with no commutativity required. -/
structure Box (M : Machine I) (n : ℕ) where
  obj : Vtx n → Batch M.N
  edge (v w) : Edge v w → Tape M (obj v) (obj w)

/-- Box of word steps, intended for `A` an assignment to vertices
of words changing by increments `Y`. -/
def strideBox {Y : Fin n → I → Tokens} {P : Battery M}
    (f : ∀ j, StepOp (Y j) P)
    (A : Vtx n → I → Tokens) (E : Battery M) : Box M n where
  obj v := ticket (A v) E P
  edge v w e := strideEdge (f e.step.choose) (A v) (A w) E

/-- Raw commutation of tape squares in one year. -/
def Box.Diamond (b : Box M n) (i : I) : Prop :=
  ∀ v w y z (e : Edge v w) (g : Edge w z) (e' : Edge v y) (g' : Edge y z),
    ((b.edge v w e).val i).seq ((b.edge w z g).val i) =
      ((b.edge v y e').val i).seq ((b.edge y z g').val i)

/-- Raw coherence of words at vertices. -/
def Paves (Y : Fin n → Tokens) (A : Vtx n → Tokens) : Prop :=
  ∀ v w (e : Edge v w), CatWords (A v) (Y e.step.choose) (A w)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
