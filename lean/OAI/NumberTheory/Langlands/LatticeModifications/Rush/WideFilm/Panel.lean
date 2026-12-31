module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.WideFilm
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Variable.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.RaiseHub

/-!
# Width at terminals and collections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.WideFilm

open Supply Emission _root_.CategoryTheory

variable {E : Type} [Field E] [NumberField E] {g : FieldSetup E}
variable {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Script}

section

variable (q : WideFilm l K S) (m : Seal.Mode)
local notation "D" => bareDepot K m

abbrev finalPair (w W : J → ℝ) :=
  q.reel.pair (w ∘ (Sigma.fst : StageIdx J → J)) (W ∘ Sigma.fst)

abbrev lift (c F : Face) (t : Terrain l y) (w W : ℝ) :
    (q.film.terminal D c F t w).C ⟶ (q.film.terminal D c F t W).C :=
  (q.reel.pair (fun _ => w) (fun _ => W)).raiseHub m c (q.film.pad F t)

variable (c F : Face) (T : J → Terrain l y) (w W : J → ℝ)

abbrev lifts :
    ∀ j, (q.film.terminal D c F (T j) (w j)).C ⟶
      (q.film.terminal D c F (T j) (W j)).C :=
  fun j => q.lift m c F (T j) (w j) (W j)

-- explicitly parameterized to fix section-variable order
abbrev liftBook (q : WideFilm l K S) (m : Seal.Mode) (V : UFrame J)
    (c F : Face) (T : J → Terrain l y) (w W : J → ℝ) :
    (q.film.collection (bareDepot K m) V c F T w).book.C ⟶
      (q.film.collection (bareDepot K m) V c F T W).book.C :=
  (q.film.collection (bareDepot K m) V c F T w).bup.send
    (q.film.collection (bareDepot K m) V c F T W).bup
    id (q.lifts m c F T w W)

end

variable {R : Theme I}
variable {b : U.Branch (stage V)}

/-- Vertical arrows are widening; right arrow is termwise on the BUP. -/
structure Panel (q : WideFilm l K S) (P : PairYears K R) (m : Seal.Mode)
    (c F : Face) (T : J → Terrain l y) (w W : J → ℝ)
    (k : Shift P.yr b (q.film.finalYears w))
    (k' : Shift P.wide b (q.film.finalYears W)) (i : R.Pad U) : Prop where
  square : CommSq
    (q.film.direct (bareDepot K m) c F T w k i)
    (P.raiseHub m c i)
    (q.liftBook m V c F T w W)
    (q.film.direct (bareDepot K m) c F T W k' i)
  via : (q.film.collection (bareDepot K m) V c F T w).bup.Via
    (q.film.collection (bareDepot K m) V c F T W).bup
    id (q.lifts m c F T w W) (q.liftBook m V c F T w W)

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.WideFilm
