module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Reframe
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Expanse

/-!
# Seal valuation and Euler readings at one mint
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Studio

open _root_.CategoryTheory DG

set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} (U : Studio ι)

/-- A unit display values the seal as such at all its prices,
reads the Euler polynomial, and even factors through expanded seals. -/
structure Valued (L : Lab ι) (m : Seal.Mode) (Y : Mint U.heart) (b : ℕ) : Prop where
  valid : U.Valid L b
  good : Y.Good 1
  bench : ((U.stage L).sec m).P.Bench b
  priced : U.test.Priced Y.metal.price b
  spec : ((U.stage L).reframe m
    (U.test.venue Y.metal.price priced.feasible).P.price
    (U.shadow Y) (U.look Y L m)).Spec m
  packet (X) : U.test.Represents Y.metal.price ((U.look Y L m).obj X)
    (((U.stage L).sec m).P.χ X)
  expand (S : U.Expanse Y) (k) : S.Earned k L b 1
  show_enter (S : U.Expanse Y) {k} : m ≤ k → ∀ z ∈ L.tube,
    (S.enter k L m).Shows (((U.stage L).sec m).P.price z) ((S.venue k).P.price z) 1
  euler (S : U.Expanse Y) {k} (le : m ≤ k) (X) :
    ((U.stage L).sec m).P.χ X = (S.venue k).P.χ ((S.enter k L m).obj X)
  sea (S : U.Expanse Y) (k) (X) :
    U.test.Represents Y.metal.price ((S.see k).obj X) ((S.venue k).P.χ X)

end OAI.NumberTheory.Langlands.LatticeModifications.Studio
