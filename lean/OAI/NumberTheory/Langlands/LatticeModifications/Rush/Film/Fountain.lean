module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Direct
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
public import OAI.NumberTheory.Langlands.LatticeModifications.Forecourt

/-!
# A source of unary wage receipts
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

structure Fountain (q : Film l K S) (D : Depot K) where
  spring {c : Face} {B : Forecourt l} (A : B.Stage c) {y} (t : Terrain l y)
    (w : ℝ) (u : Deck frame) (m : (S.theme Index).Records) :
    A.book.Bounty (D.Venue frame (q.years fun _ => w) c m)

abbrev Fountain.spray (f : q.Fountain D) (A : B.Stage c) (t : Terrain l y) (w : ℝ) :
    A.book.Bounty (q.terminal D c c t w) :=
  f.spring A t w {(q.pad c t).card} _

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
