module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Light
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Annual
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.LitCity
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Edition.Ticket

/-!
# The chamber post.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp

open _root_.CategoryTheory AG Ordnance Lab Mint WT

variable {R : Roster} [ReelBase R] {S : Shape R} {A : Ordnance S}
  {σ : Type} {E : A.Edition σ}

namespace Street

/-- Post of cells at a palette age. -/
@[instance_reducible] def post {a : ℕ} {q : Eon} {h : q.Valid S a}
    {i : R.I} {α : Type} {N : Node R.k}
    (z : Street E (h.reed i α) N) :
    Post A σ α N where
  cells := z.cells
  soon := z.soon
  q x := E.q (z.val x)
  win := z.win
  U := R.keystone q.t
  O := R.border a
  sectors := R.band a
  read x y := (z.val x).view (h.light i y)
  book x y := E.ticket (z.val x) (h.light i y)

end Street

namespace Annual

variable {i : R.I} {a l : ℕ} {α : Type} [Finite α]
  {T : Node.Tower R.k (Years S a l)}
  (C : Annual E i α T)

@[instance_reducible] def lit : LitCity A α C.city where
  soon y := (C.z y).soon
  U y := R.keystone y.val.t
  O := R.border a
  sectors := R.band a
  read {y} := (C.z y).post.read
  book {y} := (C.z y).post.book

lemma post_eq (y) : C.lit.post y = (C.z y).post := rfl

end Annual

variable (A) (d : Dial S σ)

/-- Chamber post at an age. Definitional equality with the lit city's post
for any floor below the age. -/
abbrev homePost {a : ℕ} {q : Eon} (h : q.Valid S a)
    (i : R.I) (α : Type) [Finite α] :=
  (homeStreet A d h i α).post

abbrev homeLit (i : R.I) (a l : ℕ) (α : Type) [Finite α] :=
  (home A d i a l α).lit

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
