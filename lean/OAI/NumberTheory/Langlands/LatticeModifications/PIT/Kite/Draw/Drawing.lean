module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reach

/-!
# Drawing a kite year by year

Materials for kites. To manufacture two kites in parallel (e.g. a
guarded and a visible one), supply these annual materials and check
compatible choices. `Trace` only requires the visible one to meet
`Layer.Good` eventually.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite

open Supply Sack

namespace Draw

def pool (m : Marker) : Bank :=
  if m.slots = ∅ then {m.bank with n := 1} else m.bank

def bank (m n : Marker) (first : Bool) : Bank :=
  pool (if first then m else n)

@[instance_reducible]
def annual (B : Bench) (R : Graded B.N Grade) : Machine Unit := { bench := fun _ => B, R := fun _ => R }

variable (B : Bench) (R : Graded B.N Grade)
  (b : Bank) (m n : Marker) (v : Scale)
  (X Y : B.N) (Z : Fin b.n → B.N)

/-- Bank spine of the kite. -/
@[instance_reducible]
def core : Pkt B.N Grade :=
  ⟨.fin b.n, fun j => ⟨deg (b.word j), Z j⟩⟩

def target := (v.unit m * B.rank X) ⊔ (v.unit n * B.rank Y)

def goal (j : Fin b.n) :=
  target B m n v X Y / (b.n * v.unit (b.mark j))

def face : Tokens := m.word ∪ b.union

def tab (j : Fin b.n) := face b m \ b.word j

@[instance_reducible]
def wing : Pkt B.N Grade := .single ⟨deg (face b m), X⟩

@[instance_reducible]
def ghost : Pkt B.N Grade where
  idx := Splice.chunks (b.copies v m)
  term jk := ⟨deg (b.word ((Splice.number _).symm jk).1),X⟩

structure Arm where
  rim : Mat R B.A (rubber m X) (wing B b m X)
  post : Mat R B.A (core B b Z) (ghost B b m v X)
  row : Mat R B.A (ghost B b m v X) (wing B b m X)

structure Layer where
  aux : Fin b.n → B.N
  left : Arm B R b m v X aux
  right : Arm B R b n v Y aux

variable {B R b m n v X Y Z}

def Arm.bar (a : Arm B R b m v X Z) : Mat R B.A (core B b Z) (wing B b m X) :=
  a.post.seq a.row

@[instance_reducible]
def Layer.model (d : Layer B R b m n v X Y) :
    Model B R (rubber m X) (rubber n Y) :=
  ⟨_,_,_,d.left.rim,d.left.bar,d.right.rim,d.right.bar⟩

variable {I : Type} (M : Machine I) (i : I) {X Y : M.N i} {Z : Fin b.n → M.N i}

structure Arm.Valid (a : Arm _ (M.R i) b m v X Z) (r) : Prop where
  rim : Hands M i r a.rim ∧ Glide M i a.rim
  post : Hands M i r a.post ∧ HalfIso M i a.post
  row : Hands M i r a.row ∧
    (HalfIso M i a.row ∨
      (m.slots ≠ ∅ ∧
        Splice.Clean M i b.word (tab b m) (b.copies v m) (face b m) X a.row))

structure Layer.Good (d : Layer _ (M.R i) b m n v X Y) (r) : Prop where
  rank : ∀ j, (M.bench i).rank (d.aux j) = goal _ b m n v X Y j
  left : d.left.Valid M i r
  right : d.right.Valid M i r

variable {M} (s : Station I) (a c : Stamp M)

def reserve (i) := bank (a.mark i) (c.mark i)
  (decide ((s.K i).key (a.mark i).addr ≤ (s.K i).key (c.mark i).addr))

abbrev Reel := ∀ i, Layer _ (M.R i) (reserve s a c i)
  (a.mark i) (c.mark i) (s.s i) (a.aux i) (c.aux i)

variable {s a c}

@[instance_reducible]
def kite (d : Reel s a c) : Kite M a c :=
  ⟨fun i => (d i).model.mid, fun i => (d i).model.left, fun i => (d i).model.right,
   fun i => (d i).model.la, fun i => (d i).model.lm, fun i => (d i).model.rb, fun i => (d i).model.rm⟩

class Trace : Prop where
  range {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
      {a c : Stamp M} {t} {r : Region M} {d : Reel s a c} :
    Aboard s p → a.Ticket s t → c.Ticket s t → High s a.mark →
    (High s c.mark ∨
      (∀ᶠ i in s.U.f, (s.K i).key (a.mark i).addr < (s.K i).key (c.mark i).addr)) →
    (∀ᶠ i in s.U.f, (d i).Good M i (r i)) →
    ∃ F g, (kite d).Range s t r F g

end Draw
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite
