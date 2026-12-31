module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.WideFilm.Panel
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Receipt
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Solvent.BillScaled

/-!
# Payout on a width square
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.WideFilm

open Supply Emission _root_.CategoryTheory

variable {E : Type} [Field E] [NumberField E] {g : FieldSetup E}
variable {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Script}

variable {R : Theme I}
variable {b : U.Branch (stage V)}

variable {q : WideFilm l K S} {P : PairYears K R} {m : Seal.Mode}
variable {e : P.yr.Buttons} {s : ℕ → ℕ}
variable {c F : Face} {T : J → Terrain l y} {w W : J → ℝ}
variable {k : Shift P.yr b (q.film.finalYears w)}
  {k' : Shift P.wide b (q.film.finalYears W)}
variable {i : R.Pad U} {a r : ℝ}

local notation "D" => bareDepot K m

open Filter Lab
variable [BookLaw]

lemma Panel.charge {f : q.film.Tariff (bareDepot K m)}
    (sq : q.Panel P m c F T w W k k' i)
    (law : (D).Law)
    (narr : f.Receipt e q.dials s c F T w k i a)
    (wide : f.Receipt (x := P.wide) e q.dials s c F T W k' i a)
    (pos : 0 < r)
    (h : ∀ᶠ j in V.f, (q.lift m c F (T j) (w j) (W j)).pull
      (f.fee c F (T j) (W j)) = r • f.fee c F (T j) (w j)) :
    (P.raiseHub m c i).pull (f.collect c F T W k' i) =
      r • f.collect c F T w k i := by
  have h := (narr.solvent law).bill_scaled
    (A := (D).hub P.yr c i) (B := (D).hub P.wide c i)
    (E := P.raiseHub m c i)
    (F := q.film.direct D c F T w k i)
    (G := q.film.direct D c F T W k' i)
    (f := q.lifts m c F T w W)
    (wide.solvent law) sq.via sq.square.w pos.ne' h
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.WideFilm
