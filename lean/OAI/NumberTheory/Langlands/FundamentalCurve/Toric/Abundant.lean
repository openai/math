module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Interface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Passive

/-!
# Joint non-vacuity of return hypotheses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open OC _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp Filter

/-- A single parameter set works for both return problems. -/
structure ReturnsLarge {B : Base} {G : Type} [Finite G]
    (H : Axes B.R) (S : SectorRay B G)
    (p : Nat.Primes) (R : ℝ) (c : ℤ) (W : ℕ) (w₀ M : ℝ) : Prop where
  first : ∃ U, Back (H W) S p c U
    (M⁻¹ * R * W) (R * W) (1 / 10^84 * W) M⁻¹
  large (w : ℝ) : w₀ ≤ w → ∃ U, Admissible (H w) S p R c U

/-- Given Return I unpadded, fix δ = 10⁻⁸⁴ and amplify. -/
def Abundance : Prop :=
  ∀ {B : Base} [B.Valid] {s} (r : Realization s B)
    {G : Type} [Finite G] [Nonempty G] {S : SectorRay B G} {σ : Set Nat.Primes},
  S.Good → S.r ∉ σ → ReturnI (axes r) S σ →
    ∃ (W : ℕ) (_ : 0 < W) (w₀ : ℝ), ∀ᶠ M : ℝ in atTop,
      ∃ p ∈ σ, M ≤ (p.val : ℝ) ∧
        ∃ (R : ℝ) (c : ℤ), M ≤ R ∧ M * R ≤ |(c : ℝ)| ∧
          ReturnsLarge (axes r) S p R c W w₀ M ∧
          ∀ (P : B.R.Bundle), P.Neutral → P.rank = 1 →
            ReturnsLarge ((axes r).pad P) S p R c W w₀ M

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
