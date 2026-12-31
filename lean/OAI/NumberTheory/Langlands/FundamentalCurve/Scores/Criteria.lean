module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowScores
public import OAI.NumberTheory.Langlands.FundamentalCurve.Context
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Test

/-! Uniformity, compatibility and bounds for operators. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Scores

open Filter Topology TimeGroup

variable {G : Ground} {A : Arena G} {M : Type}

/-- For test notation. -/
abbrev nu (s : Scores A M) (χ : G.Pt) (f : M) : EReal :=
  s.depth (A.inc χ) f

/-- Rank uniform continuity for the right uniformity, which on our pose group
coincides with the left uniformity. -/
def RightUC {X : Type*} [Group X] [TopologicalSpace X] [Sub M]
    (s : Scores A M) (f : X → M) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 (1 : X), ∀ x, s.rank (f (z * x) - f x) < ε

/-- Convergence uniformly in rank. -/
def UnifRank {X : Type*} [Sub M] (s : Scores A M) (f : ℕ → X → M) (g : X → M) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x, s.rank (f i x - g x) < ε

/-- Eligibility conditions incl. residue compatibility, `fc:binary:eligible`. -/
structure Eligible [Sub M] (s : Scores A M) (f : G.Z → G.Z → M) : Prop where
  strict (x y) : s.Strict (f x y)
  equivariant (x y z) : f (x*z) (y*z) = s.tr z (f x y)
  uc : s.RightUC (Function.uncurry f)
  residue (χ : G.Pt) {x x' y y'} : x • χ = x' • χ → y • χ = y' • χ →
    s.tan (A.inc χ) (f x y) = s.tan (A.inc χ) (f x' y')

/-- Higher arity eligibility. -/
structure Covariant {ι : Type*} [Sub M] (s : Scores A M) (f : (ι → G.Z) → M) : Prop where
  strict (x) : s.Strict (f x)
  equivariant (x z) : f (fun i => x i * z) = s.tr z (f x)
  uc : s.RightUC f
  residue (χ : G.Pt) {x x'} : (∀ i, x i • χ = x' i • χ) →
    s.tan (A.inc χ) (f x) = s.tan (A.inc χ) (f x')

/-- Growth condition `fc:topos:growth`. -/
def Growth (s : Scores A M) (c : Context G.Z) (f : (Fin c.n → G.Z) → M) : Prop :=
  ∀ y : Fin c.n → G.Z, ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : Fin c.n → G.Z, (∀ i j, c.part.r i j → x i / x j = y i / y j) →
      s.height (f x) ≤ C * ∑ i, scale (x i)

/-- Pole bound for a graph denominator's inverse at a pair of poses.
`f` here is the **inverse**, not the denominator itself. -/
structure Pole (s : Scores A M) (U : Pattern G.Z) (x y : G.Z) (f : M) : Prop where
  rat : s.rat f
  wandering {p} : A.Wandering p → s.StrictAt p f
  depth (χ : G.Pt) : -↑(G.D U x y χ) ≤ s.nu χ f

end OAI.NumberTheory.Langlands.FundamentalCurve.Scores
