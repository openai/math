module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Mask
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Model

/-!
# Physical tests for packing
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
open Forms Filter Topology

variable {k W : Type} [CommRing k] {P : Pool W} {M : Type} {d : M → Model k P}

/-- Family of rank-height tests on the chart. -/
structure Bench (B : Stage d) (X : Type) where
  rank : X → B.Chart → ℝ
  height : X → B.Chart → ℝ
  rank_zero (x) : rank x 0 = 0
  rank_neg (x a) : rank x (-a) = rank x a
  rank_add (x a b) : rank x (a+b) ≤ rank x a + rank x b
  rank_mul (x a b) : rank x (a*b) ≤ rank x a
  sep (a) : (∀ x, rank x a ≤ 0) → a = 0
  height_zero (x) : height x 0 = 0
  height_one (x) : height x 1 = 0
  nonneg (x a) : 0 ≤ height x a
  add (x a b) : height x (a+b) ≤ height x a + height x b
  mul (x a b) : height x (a*b) ≤ height x a + height x b

namespace Bench

variable {B : Stage d} {X : Type} (t : B.Bench X)

/-- Mask supported on one row, continuous in rank; slicing by events
proportionately cuts height for terms on disjoint words. -/
structure Feather (m : Mask B.Chart) (i : P.I) : Prop where
  mem (S) : m S ∈ B.word {i}
  rank (x S) : t.rank x (m S) ≤ mass S
  height {I} : i ∉ I → ∀ a ∈ B.word I, ∀ x S,
    t.height x (m S*a) ≤ mass S * t.height x a

/-- Completeness for sequences dominated by one height cap up to scalar. -/
def Affordable (b : X → ℝ) : Prop :=
  (∀ x, 0 ≤ b x) ∧
  ∀ (I) (a : ℕ → B.Chart) (r : ℝ), 0 ≤ r →
    (∀ n, a n ∈ B.word I) →
    (∀ n x, t.height x (a n) ≤ b x * r) →
    (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x, t.rank x (a m-a n) ≤ ε) →
    ∃ z ∈ B.word I, ∀ x, Tendsto (fun n => t.rank x (a n-z)) atTop (𝓝 0)

end Bench
end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
