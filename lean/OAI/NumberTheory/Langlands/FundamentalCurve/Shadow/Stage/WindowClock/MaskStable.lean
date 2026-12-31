module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Mask
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Subst

/-! # Stable clock and fresh masks on a strict subring -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
open Forms

variable {k W : Type} [CommRing k] {P : Pool W} {M : Type} {d : M → Model k P}

/-- A clock, invariant under row maps up to path and supporting
packing on any word (via other clocks in its component). Packing
may be restricted to a strict subring, as needed in standard recovery. -/
structure WindowClock (B : Stage d) (height : B.Chart → ℝ) (strict : B.Chart → Prop)
    (c : Clock B.Chart) : Prop where
  row (r : B.Rows) : c.Path (c.map (B.rowMap r).toRingHom)
  fresh (I : Finset P.I) : ∃ c' : Clock B.Chart, c.Path c' ∧ c'.r = c.r ∧
    ∀ (a : ℕ → B.Chart) (w : ℕ → ℝ) (C : ℝ),
      (∀ n, a n ∈ B.word I) → (∀ n, strict (a n)) → (∀ n, 1 ≤ w n) →
      (∀ n, height (a n) ≤ C * w n) → c'.mask.Packs a w

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
