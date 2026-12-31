module

public import OAI.NumberTheory.Langlands.LatticeModifications.Grille
public import OAI.NumberTheory.Langlands.BUP.Wakes

/-!
# Wide direct voyages park on screens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Emission Rush Lander
open ArithmeticShtukas Mountain

variable {E : Type} [Field E] [NumberField E] {g : FieldSetup E}
variable {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {C : Costumer K} {S : Script}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
local notation "D" => bareDepot K Seal.Mode.direct

variable {R : Theme I} {b : U.Branch (stage V)}

namespace Lander.Plate

variable (P : Plate l C S) (A : P.wideFilm.reel.Layout)

/-- From a specified hub object to the screens. -/
def Arrival (x : Years K R) {c : Face} (F : Face) (T : J → Terrain l y) (W : J → ℝ)
    (k : Shift x b ((P.dressed A).film.finalYears W))
    (i : R.Pad U) (e : Beam c) (s : ℚ) (X : ((D).hub x c i).C.Obj) : Prop :=
  ((P.dressed A).film.collection D V c F T W).bup.Wakes
    (fun j => P.grille A F (T j) (W j) e s)
    (((P.dressed A).film.direct D c F T W k i).obj X)

/-- Lift a source home; it reaches a screened place on the wide voyage. -/
def Parks (x : PairYears K R) (c F : Face) (T : J → Terrain l y) (W : J → ℝ)
    (k : Shift x.wide b ((P.dressed A).film.finalYears W))
    (i : R.Pad U) : Prop :=
  ∀ ⦃e : Beam c⦄, e.Positive → ∀ ⦃s⦄, ∀ X ∈ e.home x.yr U i.data s,
    P.Arrival A x.wide F T W k i e s ((x.raiseHub .direct c i).obj X)

open _root_.CategoryTheory
variable {P A}
variable {c F : Face} {T : J → Terrain l y} {W : J → ℝ}
variable {i : R.Pad U} {e : Beam c} {s : ℚ}

lemma Arrival.iso {x : Years K R} {k : Shift x b ((P.dressed A).film.finalYears W)}
    {X Y} (h : P.Arrival A x F T W k i e s X) (iso : X ≅ Y) :
    P.Arrival A x F T W k i e s Y :=
  BUP.Wakes.iso h (((P.dressed A).film.direct D c F T W k i).h.mapIso iso)

end Lander.Plate

end OAI.NumberTheory.Langlands.LatticeModifications
