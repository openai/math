module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Fountain
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Fleet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.CarryBack

/-!
# Spring collection

Flow through a direct shot, at a fixed unilateral terrain.
Note the rate normalization.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission Filter Wall

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y y' : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
  [Serre.Available.{0}] {D : Depot K}
  {R : Theme I} {x : Years K R} {b : U.Branch (stage V)}
  {c c' F : Face} {B C : Forecourt l}

open Ordnance.ChartBook

def Fountain.flow (f : q.Fountain D) (A : B.Stage c) (t : Terrain l y)
    (W : J → ℝ) (k : Shift x b (q.finalYears W)) (i : R.Pad U) (r : ℝ) :
    A.book.Bounty (D.hub x c i) :=
  (Bounty.group V (fun j => f.spray A t (W j))).back
    (q.direct D c c (fun _ => t) W k i) r

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
