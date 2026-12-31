module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Aura
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Reins
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Booth

/-! Sails: unary booths for brackets. -/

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

structure Sail (e : Eagle s Ω) (x : Pod B M) where
  π : e.P.O.Prices x.P
  d : Bool

abbrev Sail.fee (i : Sail e x) : x.P.Yaw → e.P.O.Fee :=
  Ministry.Floor.yawRate i.π

abbrev width (a : Bracket x y) := a.left.width + a.right.width

lemma Sail.fee_zero (i : Sail e x) : i.fee 0 = 0 := by
  rw [Sail.fee, Ministry.Floor.yawRate, map_zero, map_zero, map_zero]

variable [Serre.Available.{0}] {r : PIT.Station I}
variable (Q : Ministry.Floor r h e) (i : Sail e x) (k : Sail e y)

open Classical in
def booth : Booth (Worth.Mask S) (dial Q) x y where
  chest a :=
    if a.right.yaw = 0 then
      chest Q i.d (i.fee a.left.yaw) (width a) a.box
    else
      chest Q k.d (k.fee a.right.yaw) (width a) a.box

abbrev bourse := (booth Q i k).bourse Ω

lemma booth_left {a : Bracket x y} (ha : a.right.yaw = 0) :
    (booth Q i k).chest a = chest Q i.d (i.fee a.left.yaw) (width a) a.box := by
  simp only [booth, ite_eq_left ha]

lemma booth_right {a : Bracket x y} (ha : a.left.yaw = 0) :
    (booth Q i k).chest a = chest Q k.d (k.fee a.right.yaw) (width a) a.box := by
  by_cases hb : a.right.yaw = 0
  · rw [booth_left _ _ _ hb, ha, hb, Sail.fee_zero, Sail.fee_zero]
    rfl
  · simp only [booth, ite_eq_right hb]

end OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse
