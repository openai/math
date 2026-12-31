module

public import OAI.NumberTheory.Langlands.LatticeModifications.Spire
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.SameBall

/-! # Bidding via the centers -/

@[expose] public section

noncomputable section
open Set Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

open MGL FieldSetup

/-- Endpoint conditions. Compare fees only through the marked endpoints.
`side` is for the link orientation. Here `root` is on `side`.
`Z` is a specified family: in the full-return use, can just mark
endpoints at the horizon. -/
def Bow (s : Spire l) (a : ℝ) (root opp : s.q.Pair → ℝ)
    (side : Bool) (Ω : Set (Offset S.n F)) (Z : ℝ → Set s.q.Pair) : Prop :=
  ∃ u θ C : ℝ, 0 ≤ u ∧ 0 < θ ∧
    (∀ H ∈ Ioc 0 C, ∀ z ∈ Z H,
      ∀ x, SameBall s.q x z H →
      u * H ≤ root x ∧
        ∀ g ∈ Ω, ∀ y : s.q.Pair,
          (if side then y.Link x s.w (H/θ) g else x.Link y s.w (H/θ) g) →
          u * H + a * (H/θ) ≤ opp y) ∧
    ∀ ε : ℝ, 0 < ε → ∀ x, 0 < root x →
      ∃ H ∈ Ioc 0 C, ∃ z ∈ Z H,
        ∃ h ∈ Ioc 0 H, SameBall s.q x z h ∧ root x ≤ u * h + ε

/-- Here fees in **left-right** order. -/
def Arc (s : Spire l) (a : ℝ) (f g : s.q.Pair → ℝ)
    (side : Bool) (Ω : Set (Offset S.n F)) (Z : ℝ → Set s.q.Pair) : Prop :=
  Bow s a (if side then g else f) (if side then f else g) side Ω Z

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
