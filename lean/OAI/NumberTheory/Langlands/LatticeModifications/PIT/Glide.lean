module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dial.Stencil
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Swarm

/-!
# Corridor glide steps

At a single year, there are two basic kinds of matrix:
* diagonal mint coins
* half-isomorphism (one sided inverse)

A corridor changes batch presentations at fixed current width and
marker, given fresh positive and negative reserves of that width.
The steps are of these types; intermediate weights those of endpoints.
Thus one can check a corridor step even after whiskering in
a larger test (e.g., composite markers), as long as the totals are
well formed and masses comparable.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply

variable {I : Type} (M : Machine I) (i : I) {p q : Pkt (M.N i) Grade}

def Gild (f : Mat (M.R i) (M.bench i).A p q) :=
  ∃ (A B D : p.idx → Tokens) (X : p.idx → M.N i)
    (a : Dial M i p A X) (b : Dial M i q B X) (v : ∀ j, EntryCoin M i (D j)),
    (∀ j, Mint M i (D j) (v j)) ∧ a.Ink b v f

def HalfIso (f : Mat (M.R i) (M.bench i).A p q) :=
  ∃ g : Mat (M.R i) (M.bench i).A q p,
    f.seq g = Mat.id _ _ _ ∨ g.seq f = Mat.id _ _ _

def Glide (f : Mat (M.R i) (M.bench i).A p q) :=
  Gild M i f ∨ HalfIso M i f

def Hands (r : (M.bench i).S.Region) (f : Mat (M.R i) (M.bench i).A p q) :=
  ∀ j k, (M.bench i).s.Supports r (f.at j k).arr

def heft (p : Pkt (M.N i) Grade) :=
  ∑ j, (M.bench i).rank (p.term j).aux

def fuel (p : Pkt (M.N i) Grade) :=
  Finset.univ.biUnion (fun j => word (p.term j))

def Decked (p : Pkt (M.N i) Grade) (K : Kit) (x : Qty) (m : Marker) :=
  ∀ j, deg (word (p.term j)) = (p.term j).g ∧
    K.Marked (word (p.term j)) m ∧
    (word (p.term j)).width = x

structure Pier (M : Machine I) (i) (p : Pkt (M.N i) Grade) where
  high : Pkt (M.N i) Grade
  back : Pkt (M.N i) Grade
  rise : Mat (M.R i) (M.bench i).A p high
  descend : Mat (M.R i) (M.bench i).A back high

structure Corridor (M : Machine I) (i) (p q : Pkt (M.N i) Grade) where
  left : Pier M i p
  right : Pier M i q
  span : Mat (M.R i) (M.bench i).A left.back right.back

variable {M i}

structure Pier.Stands (c : Pier M i p) (r : (M.bench i).S.Region) (E : Tokens)
    (K : Kit) (x : Qty) (m : Marker) : Prop where
  rise : Gild M i c.rise ∧ Hands M i r c.rise
  descend : Gild M i c.descend ∧ Hands M i r c.descend
  high : Decked M i c.high K x m ∧ heft M i c.high = heft M i p ∧
    fuel M i c.high ⊆ fuel M i p ∪ E
  back : Decked M i c.back K x m ∧ heft M i c.back = heft M i p ∧
    fuel M i c.back ⊆ fuel M i p ∪ E

structure Corridor.Stands (c : Corridor M i p q) (r : (M.bench i).S.Region) (E : Tokens)
    (K : Kit) (x : Qty) (m : Marker) : Prop where
  left : c.left.Stands r E K x m
  right : c.right.Stands r E K x m
  span : HalfIso M i c.span ∧ Hands M i r c.span

variable {s : Station I} {a b : Batch M.N}

def Tape.Glides (f : Tape M a b) (U : UFrame I) :=
  ∀ᶠ i in U.f, Glide M i (f.val i)

/-- A current-width marked moment. -/
structure Moment (s : Station I) (a : Batch M.N) (x : Qty) (y : I → Qty)
    (m : I → Marker) (c : ℝ) : Prop where
  near : Near s y x
  deck : ∀ᶠ i in s.U.f, Decked M i (a i) (s.K i) (y i) (m i) ∧
    (m i).slots = s.F.slots ∧ s.Gate (m i)
  allowed : Allowed s.U s.K s.F a.use
  spare : RoleSpare s.U a.use
  mass : Filter.Tendsto (fun i => weight M a i * s.unit m i) s.U.f (nhds c)

/-- Slot for a corridor; spare positive and negative words required. -/
structure Docking (M : Machine I) (i : I) (p q : Pkt (M.N i) Grade)
    (r : (M.bench i).S.Region) (A B : Tokens) (K : Kit) (x : Qty) (m : Marker) : Prop where
  bank : (M.bench i).S.Bank r
  left : Decked M i p K x m
  right : Decked M i q K x m
  width : A.width = x
  neg : B.width = -x
  disj : Disjoint A B
  fresh : Disjoint (A ∪ B) (fuel M i p ∪ fuel M i q)
  before : K.Before (A ∪ B) m.word

class PierKit : Prop where
  corridor {I : Type} {M : Machine I} {i : I}
      {p q : Pkt (M.N i) Grade} {r A B K x m} :
    Spigot.Supply (M.bench i).rank → Docking M i p q r A B K x m →
      ∃ c : Corridor M i p q, c.Stands r (A ∪ B) K x m
  wr {I : Type} {M : Machine I} {i : I} {p q : Pkt (M.N i) Grade}
      {f : Mat (M.R i) (M.bench i).A p q} (t : Pkt (M.N i) Grade) :
    Glide M i f →
    (∀ x, deg (word (t.term x)) = (t.term x).g) →
    Disjoint (fuel M i t) (fuel M i p ∪ fuel M i q) →
    Glide M i (f.wr t)
  wl {I : Type} {M : Machine I} {i : I} {p q : Pkt (M.N i) Grade}
      {f : Mat (M.R i) (M.bench i).A p q} (t : Pkt (M.N i) Grade) :
    Glide M i f →
    (∀ x, deg (word (t.term x)) = (t.term x).g) →
    Disjoint (fuel M i t) (fuel M i p ∪ fuel M i q) →
    Glide M i (f.wl t)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
