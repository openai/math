module

public import OAI.NumberTheory.Langlands.LatticeModifications.BasculeFreight
public import OAI.NumberTheory.Langlands.LatticeModifications.BasculeTicket
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Grilles

/-!
# Crossing into the park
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

open Filter

variable {R : Theme I} {b : U.Branch (stage V)}
variable {P : Plate l C S} {A : P.wideFilm.reel.Layout}

variable {x : PairYears K R} {e : x.yr.Buttons} {n : ℕ → ℕ}
variable {c F : Face} {T : J → Terrain l y} {w W : J → ℝ}
variable {k : Shift x.yr b ((P.dressed A).film.finalYears w)}
variable {k' : Shift x.wide b ((P.dressed A).film.finalYears W)}
variable {i : R.Pad U} {r : ℝ}

/-- The framing square transports the narrow traveller to the park. -/
lemma Lander.Plate.Grilles.parks
    (gates : P.Grilles) (goods : (P.dressed A).film.Freights)
    (hw : ∀ᶠ j in V.f, 1 ≤ w j) (le : w ≤ W)
    (narr : (P.dressed A).film.Shot e (P.dressed A).dials n c F T w k i r)
    (wide : (P.dressed A).film.Shot (x := x.wide) e (P.dressed A).dials n c F T W k' i r)
    (panel : (P.dressed A).Panel x .direct c F T w W k k' i) :
    P.Parks A x c F T W k' i := by
  intro a ha s X hX
  refine (goods narr hX).cross panel.via panel.square ?_
  filter_upwards [hw, narr.choir.rows, wide.choir.rows] with j hwj nj wj
  exact gates A (t := T j) (F := F) (n := n) (s := s) hwj (le j) ⟨nj,wj⟩ ha

end OAI.NumberTheory.Langlands.LatticeModifications
