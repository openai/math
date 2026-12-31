module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Redeem
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Home
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
public import OAI.NumberTheory.Langlands.LatticeModifications.Correct

/-!
# Landing a tester on a counter
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory PIT Collapse Wall

variable {I : Type} {R : Roster} {S : Wall.Shape R} {M : Machine I}
    {σ D : Type} [Finite σ] [AddCommGroup D]
    {Q : Counter S σ}

def Scene.blankPassbook {L : Lab σ} (A : Scene L) (d : Direction L) :
    A.Passbook d where
  till := {
    home := {
      C := A.house.C
      P := ⟨fun _ => A.house.P.price 0, fun _ => 0⟩
    }
    mark := fun _ => ⟨_,𝟙 _⟩
  }
  seed := A.eval

namespace Teller

/-- Mirroring fees on the yaw dial. -/
structure Berth (M : Machine I) (D : Type) [AddCommGroup D]
    (Q : Counter S σ) where
  B : Playbill M D Q.ι
  bill : Q.E →+ D

namespace Berth

variable (P : Berth M D Q)

abbrev mint := P.B.reader.heart.mint
abbrev feasible := P.B.test.Feasible P.mint.metal.C
abbrev relief := Q.relief P.B.edict P.bill

@[instance_reducible] def till (a : P.feasible) : Till Q.dir :=
  Counter.Covenant.cash Q P.B.test P.relief P.mint.metal.price a

abbrev seed := P.B.studio.shadow P.mint


variable (A : Scene (Lab.orthant σ)) (i : A.seed.Map P.B.seeds)

/-- Passbook when feasible. -/
@[instance_reducible] def logbook (a : P.feasible) : A.Passbook Q.dir where
  till := P.till a
  seed := P.seed.pre i

open Classical in
def passbook : A.Passbook Q.dir :=
  if a : P.feasible then P.logbook A i a else A.blankPassbook _

theorem passbook_eq (a : P.feasible) :
    P.passbook A i = P.logbook A i a := dite_eq_left a

end Berth
end Teller
end OAI.NumberTheory.Langlands.LatticeModifications
