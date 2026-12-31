module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Fountain.Calm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Backlit

/-! # A quieting criterion on the annual booths -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission _root_.Filter Wall

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y y' : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
  [Serre.Available.{0}] {D : Depot K}
  {R : Theme I} {x : Years K R} {b : U.Branch (stage V)}
  {c c' F : Face} {B C : Forecourt l}

namespace Fountain

variable {M : Seal.Mode}

abbrev port (q : Film l K S) (c : Face) (t : Terrain l y) (w : ℝ) :=
  (q.years fun _ => w).scene frame c (q.pad c t).data

/-- The annual terminal bounties come from booths,
lit at decreasing cost with width. -/
def Hush (f : q.Fountain (bareDepot K M)) (A : B.Stage c) (t : Terrain l y) :=
  ∃ s : ∀ w, A.book.Stand (port q c t w),
    f.spray A t = (fun w => (s w).bounty M) ∧
    ∀ z, A.book.shelf.Active z →
      ∃ n, ∃ δ : ℝ → ℝ, Tendsto δ atTop (nhds 0) ∧
        ∀ᶠ w in atTop, (q.years fun _ => w).Backlit frame (q.pad c t).data
          (A.book.q z) n (δ w) ((s w).book z)

end Fountain
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
