module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.ProductStates

/-!
# Split states and motion toward the quotient reading

Same definitions and credits as in the finite wire calculus;
also Sky.Mast for the fractions and minimization.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped Alphabet unitInterval NNReal

namespace SplitCurve

variable [Digit] (A : Arena) (Q K : Type)
open Split

variable {A Q K}

-- Like D.Split products
abbrev products : Set (A (Q × K)) := Split.products (W := Type)

def cost (s : ℝ≥0) (x y : A (Q × K)) : ℝ := dist (raise s x) (raise s y) ^ 2
def waste (s : ℝ≥0) (x : A (Q × K)) : ℝ := cost s x (gradeStep s x)
def fraction (s : ℝ≥0) (x : A (Q × K)) : ℝ := A.length (splitQ (gradeStep s x))

def sliver (s t : ℝ≥0) : I := ⟨min (s / (t:ℝ)) 1, by
  constructor
  · exact le_min (by positivity) zero_le_one
  · exact min_le_right _ _⟩

variable (A Q K) [Alphabet Q] [Alphabet K]

structure Motion : Prop where
  nonexpanding (s : ℝ≥0) (x y : A (Q × K)) : dist (raise s x) (raise s y) ≤ dist x y
  shifts (s : ℝ≥0) (x : A (Q × K)) (b : ℝ) :
    raise s (A.shift x b) = A.shift (raise s x) b
  flows (s : ℝ≥0) (x : A (Q × K)) :
    Tendsto (fun t => chord x (A.readRay Prod.fst t) (sliver s t)) atTop (𝓝 (raise s x))
  decreasing (x y : A (Q × K)) : Antitone (fun s => cost s x y)
  rigid (s : ℝ≥0) {x y : A (Q × K)} : x ∈ products → y ∈ products →
    dist (raise s x) (raise s y) = dist x y
  product (s : ℝ≥0) (x : A (Q × K)) : gradeStep s x ∈ products
  projects (s : ℝ≥0) (x : A (Q × K)) {y : A (Q × K)} : y ∈ products →
    waste s x + dist (gradeStep s x) y ^ 2 ≤ cost s x y
  controls (x : A (Q × K)) {s t : ℝ≥0} : s ≤ t →
    dist (gradeStep s x) (gradeStep t x) ^ 2 ≤ cost t x (gradeStep s x) - waste t x ∧
    cost t x (gradeStep s x) ≤ waste s x
  fixed (s t : ℝ≥0) : gradeStep s (A.readRay (Prod.fst : Q × K → Q) t) = A.readRay Prod.fst t
  enough (s : ℝ≥0) (x : A (Q × K)) : -entropy x Prod.fst ≤ fraction s x
  low (s : ℝ≥0) (x : A (Q × K)) :
    waste s x + dist (gradeStep s x) (gradeStep 0 x) ^ 2 +
      2 * s * (fraction s x - fraction 0 x) + s ^ 2 * width Q ≤
    dist (raise s x) (gradeStep 0 x) ^ 2
  high (s : ℝ≥0) (x : A (Q × K)) :
    dist (raise s x) (gradeStep 0 x) ^ 2 ≤
    waste 0 x + 2 * s * (-entropy x Prod.fst - fraction 0 x) + s ^ 2 * width Q
  rate (x : A (Q × K)) {s : ℝ≥0} : 0 < s →
    fraction s x + entropy x Prod.fst ≤ (waste 0 x - waste s x) / (2 * s)

/-- W-isometry assertion on products, in factor coordinates. -/
structure Transfer (A : Arena) (Q K : Type) : Prop where
  iso (b : ℝ) (x x' : A Q) (y y' : A K) :
    dist (A.shift x b ⊠ y) (A.shift x' b ⊠ y') = dist (x ⊠ y) (x' ⊠ y')
  inverse (b : ℝ) (x : A Q) : A.shift (A.shift x b) (-b) = x
  wet (b : ℝ) : WMap (fun x : A Q => A.shift x b)
  loops (u : C(Circle, A (Q × K))) : (∀ z, u z ∈ products) →
    ∃ (v : C(Circle, A Q)) (w : C(Circle, A K)),
      ∀ z, u z = v z ⊠ w z

end SplitCurve

structure Apex : Prop where
  split [Digit] : SplitLaw
  grade [Digit] : GradeLaw
  motion [Digit] (A : Arena) (Q K : Type) [Alphabet Q] [Alphabet K] : SplitCurve.Motion A Q K
  transfer [Digit] (A : Arena) (Q K : Type) : SplitCurve.Transfer A Q K

end OAI.NumberTheory.Transcendence.PeriodBounds.Arena
