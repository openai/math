module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Mask
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Subst

/-!
# Clock supply for a single stage
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
open Forms

variable {k W : Type} [CommRing k] {P : Pool W} {M : Type} {d : M → Model k P}

/-- Clock with fresh-mask property. Its component is preserved by row
movements that preserve vanishing loci. -/
structure ClockWorks (B : Stage d) (height : B.Chart → ℝ) (c : Clock B.Chart) : Prop where
  row (r : B.Rows)
      (h₁ : ∀ p, ∃ n : ℕ, 0 < n ∧ c.r p ∣ B.rowMap r (c.r p) ^ n)
      (h₂ : ∀ p, ∃ n : ℕ, 0 < n ∧ B.rowMap r (c.r p) ∣ c.r p ^ n) :
    c.Path (c.map (B.rowMap r).toRingHom)
  fresh (I : Finset P.I) : ∃ c' : Clock B.Chart, c.Path c' ∧ c'.r = c.r ∧
    ∀ (a : ℕ → B.Chart) (w : ℕ → ℝ) (C : ℝ),
      (∀ n, a n ∈ B.word I) → (∀ n, 1 ≤ w n) →
      (∀ n, height (a n) ≤ C * w n) → c'.mask.Packs a w

/-- Supply for all pairwise comaximal gates. -/
def HasMasks (B : Stage d) (height : B.Chart → ℝ) : Prop :=
  ∀ r, (∀ p q, p ≠ q → ∃ u v, r p*u+r q*v = 1) →
    ∃ c, B.ClockWorks height c ∧ c.r = r

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
