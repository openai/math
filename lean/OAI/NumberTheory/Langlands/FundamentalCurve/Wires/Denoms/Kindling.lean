module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires
public import OAI.NumberTheory.Langlands.FundamentalCurve.Far

/-! # Extra hypotheses for the burner perturbation -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
open Filter Topology Scores Ground
open scoped Ac

variable {G : Ground} [G.Places] {A : Arena G} {k : Type} [Field k]
  (W : Wires A k)

/-- Pencil coefficient exists for two-term commuting pencils. -/
def Pencil : Prop :=
  ∃ (X : W.C) (t : Mor X X), 0 < W.size X ∧ W.score.Clear t ∧
    ∀ {Y : W.C} (a b : Mor Y Y), a ≫ₐ b = b ≫ₐ a →
      (∃ e : IsoA Y Y, e.hom = b) →
        ∃ e : IsoA _ _, e.hom = a ▷ₐ X + b ⊗ₐ t

/-- The point is not over p. -/
def Away (p : Nat.Primes) (x : A.Pt) : Prop :=
  ∀ χ, A.inc χ = x → G.place χ ≠ some p

/-- Can make one-leg gates localizing on the whole orbit at p. -/
def Coals : Prop :=
  ∀ (p : Nat.Primes) (r : ℝ), 0 < r →
    ∃ (Y : W.C) (c : Mor Y Y), 0 < W.size Y ∧ W.score.Strict c ∧
      (∀ χ, G.place χ = some p → (r : EReal) ≤ W.score.depth (A.inc χ) c) ∧
      ∀ q, Away p q → W.score.q q 0 c = W.size Y
