module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Dispatch

/-! Bow and stern orientations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse

open scoped Ac
open PIT LongBridge Ministry Clerk Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω} {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}

open Peak Rees _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall

variable {R : Roster} {B : Wall.Shape R} {x y : Pod B M}

def Faces (i : Sail e x) (k : Sail e y) (a : Bracket x y)
    (d : Bool) (z : e.P.O.Fee) :=
  (a.right.yaw = 0 ∧ d = i.d ∧ z = i.fee a.left.yaw) ∨
  (a.left.yaw = 0 ∧ d = k.d ∧ z = k.fee a.right.yaw)

variable {v : Arena B M} {q : Duo x y v} {a : Bracket x y}

lemma exists_faces (i : Sail e x) (k : Sail e y)
    {b} (ha : Bracket.Open q b a) : ∃ d z, Faces i k a d z := by
  rcases ha.single with h|h
  · exact ⟨_, _, Or.inr ⟨h, rfl, rfl⟩⟩
  · exact ⟨_, _, Or.inl ⟨h, rfl, rfl⟩⟩

variable {i : Sail e x} {k : Sail e y}
variable {d : Bool} {z : e.P.O.Fee}

lemma Faces.move {a' : Bracket x y} (t : Faces i k a d z)
    (l : a.left.yaw = a'.left.yaw) (r : a.right.yaw = a'.right.yaw) :
    Faces i k a' d z := by
  rw [Faces, ← l, ← r]
  exact t

variable {r : PIT.Station I} (Q : Ministry.Floor r h e)

lemma Faces.opens [Serre.Available.{0}] (t : Faces i k a d z) :
    (booth Q i k).chest a = chest Q d z (width a) a.box := by
  rcases t with ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
  · exact booth_left _ _ _ u
  · exact booth_right _ _ _ u

variable {Q} {paint : Worth.Paint S r} {c j : ℚ}

lemma Faces.valid (t : Faces i k a d z) (g : FundedRow Q paint i k c a j) :
    e.P.O.Valid z := by
  rcases t with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact g.left.yaw.live.valid
  · exact g.right.yaw.live.valid

lemma Faces.fund (t : Faces i k a d z) (g : FundedRow Q paint i k c a j) :
    Fund Q paint d z (width a) j := by
  rcases t with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact g.left.fund
  · exact g.right.fund

end OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse
