module

public import OAI.NumberTheory.Langlands.FundamentalCurve.BinaryResults
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shield
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.IsProfile.Profile

/-! # Scope example: statement, box predicate -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
open Filter Topology Scores Ground
open scoped Ac

variable {G : Ground} [G.Places] {A : Arena G} {k : Type} [Field k]
  {W : Wires A k}

/-- Witness to `fc:binary:loss`. Quotient identities in both orientations
by commutation. We even have a potential margin division problem:
`P` satisfies inversion bounds, though it's not required to be a denominator. -/
def Loss (S : W.Denoms) : Prop :=
  ∃ (U F : Pattern G.Z) (X : W.C) (D P f : G.Z → G.Z → Mor X X),
    U.IsProfile ∧ F.IsProfile ∧ U.Margin F ∧ S.Selected D ∧ S.Selected P ∧
    G.Tests W.score.nu F D ∧ W.Shield U P ∧
    (∀ x y, (∃ e : IsoA X X, e.hom = P x y) ∧
      f x y ≫ₐ P x y = D x y ∧ P x y ≫ₐ f x y = D x y) ∧
    W.score.Eligible f ∧ ¬ G.Tests W.score.nu F f ∧
    ∀ γ : Ultrafilter G.Far, Tendsto Far.prime (γ : Filter G.Far) cofinite →
      ∀ a, (F a : EReal) ≤ farOrder γ W.score.nu f a

/-- Intermediate witness: exhibits `P` having loss at `p` for the
profile pair `H,U` of the gate being perturbed. -/
structure BurnBox (S : W.Denoms) (H U : Pattern G.Z) (p : Nat.Primes)
    {X : W.C} (P : G.Z → G.Z → IsoA X X) : Prop where
  pos : 0 < W.size X
  sel : S.Selected (fun x y => (P x y).hom)
  away (x y) (χ) : G.place χ ≠ some p → W.score.StrictAt (A.inc χ) (P x y).inv
  pole (x y) : U (x / y) = 0 → W.score.Pole U x y (P x y).inv
  depth (x y) (χ) : G.place χ = some p → U (x / y) = 0 →
    G.D H x y χ ≤ W.score.nu χ (P x y).hom

def ManyBoxes (S : W.Denoms) : Prop :=
  ∀ {H U : Pattern G.Z}, H.IsProfile → H.Margin U → U.IsProfile → U ≠ 0 →
    ∀ᶠ p in cofinite, ∃ (X : W.C) (P : G.Z → G.Z → IsoA X X), S.BurnBox H U p P
