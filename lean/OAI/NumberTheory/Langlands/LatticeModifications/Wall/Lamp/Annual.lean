module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Street
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reel

/-!
# An annual cabinet and the chamber city.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Ordnance Lab Mint

namespace Lamp

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {a l : ℕ} {σ : Type}

structure Annual (E : A.Edition σ) (i : R.I) (α : Type)
    (T : Node.Tower R.k (Years S a l)) where
  z (y : Years S a l) : Street E (y.2.1.reed i α) (T.obj y)

namespace Annual

variable [ReelBase R]
  {i : R.I} {α : Type} [Finite α]
  {E : A.Edition σ} {T : Node.Tower R.k (Years S a l)}
  (C : Annual E i α T)

@[instance_reducible] def cabinet : Cabinet E T where
  r y := y.2.1.reed i α
  z := C.z
  down {x y} e := x.2.1.down y.2.1 e i α

abbrev city := C.cabinet.city

end Annual

variable [ReelBase R] (A) (d : Dial S σ)

/-- Cells in the chamber at an age. No dependence on the floor used
when assembling these ages into a tower. -/
@[instance_reducible] def homeStreet {q} (h : Eon.Valid q S a)
    (i : R.I) (α : Type) [Finite α] :
    Street (A.chamber d) (h.reed i α) (h.node i α) where
  cells := A.Cell (h.layer i α)
  val X := X
  win X :=
    ⟨_, X.M.special.gdMap.trans (h.reed i α).openDry_equivariant.map⟩

variable (i : R.I) (a l : ℕ) (α : Type) [Finite α]

@[instance_reducible] def home :
    Annual (A.chamber d) i α (S.reel i a l α) where
  z y := homeStreet A d y.2.1 i α

abbrev homeCity := (home A d i a l α).city

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
