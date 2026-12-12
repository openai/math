module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Local
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Data.Set.Card

/-! # Determinant polygons and integral boxes

Shared definitions and proof-independent statements for paper 6
(cor:boxes and cor:critical). The two main claims in this file are
`IntegralBoxTheorem` and `CriticalBoxTheorem`.

We phrase power-exponent conclusions with arbitrary real losses, and
perturbations with inclusions (all bounds tightened or loosened by the
common power); in particular, the formulation handles factor-by-factor
`H^{o(1)}` perturbations.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open Filter Module

/-! ## Determinant polygon conventions

Rather than specifying a polygon as a subset of the plane we specify
its slopes. We give the characterization of "lower convex envelope"
by nondecreasing slopes, domination by the data points, and attainment
at vertices. We will also prove this implies maximality of the polygon
among all nondecreasing slopes satisfying the domination property.

Quantities indexed by slope index are numbered from 0. -/

def IsVertex (n : ℕ) (γ : ℕ → ℝ) (g : ℕ) : Prop :=
  g ≤ n ∧ (g = 0 ∨ g = n ∨ γ (g - 1) < γ g)

def numSlopesLE (n : ℕ) (γ : ℕ → ℝ) (s : ℝ) : ℕ :=
  ((Finset.range n).filter (γ · ≤ s)).card

section
variable {K d : Type} [Field K] [Fintype d]

def ordinate (γ : ℕ → ℝ) (g : ℕ) : ℝ := ∑ i ∈ Finset.range g, γ i

structure IsLowerPolygon (c : Submodule K (d → K) → ℝ) (γ : ℕ → ℝ) : Prop where
  mono : MonotoneOn γ (Set.Iio (Fintype.card d))
  le (W : Submodule K (d → K)) : ordinate γ (finrank K W) ≤ c W
  attains {g : ℕ} : IsVertex (Fintype.card d) γ g →
    ∃ W : Submodule K (d → K), finrank K W = g ∧ c W = ordinate γ g

def score (c : Submodule K (d → K) → ℝ) (s : ℝ) (W : Submodule K (d → K)) : ℝ :=
  s * finrank K W - c W

/-- Assertion that W is the largest maximizing space. -/
structure IsLargest (c : Submodule K (d → K) → ℝ) (s : ℝ)
    (W : Submodule K (d → K)) : Prop where
  le (U) : score c s U ≤ score c s W
  greatest {U} : score c s U = score c s W → U ≤ W

/-- Result about maximizing spaces. -/
structure HasFace (c : Submodule K (d → K) → ℝ) (γ : ℕ → ℝ)
    (s : ℝ) (W : Submodule K (d → K)) : Prop extends IsLargest c s W where
  score_eq : score c s W = ∑ i ∈ Finset.range (Fintype.card d), max (s - γ i) 0
  dim_eq : finrank K W = numSlopesLE (Fintype.card d) γ s
end

/-! ## Box conclusions -/

section

variable {X : Type}

/-- A robust count exponent: the lower and upper estimates with each
loss ε hold still with an arbitrary set sandwiched between tightening
and loosening all marked bounds by a certain power δ. -/
def HasCount (box : ℝ → ℝ → Set X) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ H : ℝ in atTop, ∀ T : Set X, box H (-δ) ⊆ T → T ⊆ box H δ →
      T.Finite ∧ H ^ (a - ε) ≤ (T.ncard : ℝ) ∧ (T.ncard : ℝ) ≤ H ^ (a + ε)

variable {K d : Type} [Field K] [Fintype d]

/-- Box results for a given s. Here `box H s e` is a set of lattice
points, with dilation parameter (at infinity) s and relaxation e at
all marked places, i.e. multiplying all marked bounds by `H^e`. -/
structure HasBoxFace (ι : X → d → K) (box : ℝ → ℝ → ℝ → Set X)
    (D : ℝ) (c : Submodule K (d → K) → ℝ) (γ : ℕ → ℝ)
    (s : ℝ) (W : Submodule K (d → K)) : Prop extends HasFace c γ s W where
  count : HasCount (fun H => box H s) (D * score c s W)
  upper : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℝ in atTop,
    Submodule.span K (ι '' box H s δ) ≤ W
  lower (r : ℝ) (h : ∀ i < Fintype.card d, γ i ≤ s → γ i < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℝ in atTop,
      W ≤ Submodule.span K (ι '' box H r (-δ))

/-- Box minima have the specified exponents. We state this directly
in terms of rank (the defining condition on a successive minimum):
at target exponent ± ε we have passed the threshold in the
respective directions, even allowing independent row-bound
perturbations by an appropriately small power.

Explicitly, when measured from a baseline dilation parameter s, to
dilate the infinity bounds by `H^{γ i - s + ε}` means changing
the parameter to γ i + ε. By `past`, the resulting lattice points
include i+1 independent ones, and with −ε in place of +ε they include
no such list. Thus the (i+1)st successive minimum (infimum of dilation
factors giving that rank) is `H^{γ i - s + o(1)}`. -/
structure HasBoxMinima (ι : X → d → K) (box : ℝ → ℝ → ℝ → Set X)
    (γ : ℕ → ℝ) : Prop where
  past (i : ℕ) (hi : i < Fintype.card d) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℝ in atTop,
      i < finrank K (Submodule.span K (ι '' box H (γ i + ε) (-δ))) ∧
      finrank K (Submodule.span K (ι '' box H (γ i - ε) δ)) ≤ i

end

/-! ## Integral boxes (cor:boxes) -/

scoped instance boxFactPrime (p : Nat.Primes) : Fact (Nat.Prime p) := ⟨p.2⟩

/-- Integral weighted-box data at the given primes and infinity. -/
structure BoxData (S : Finset Nat.Primes) (d : Type) where
  real : Tests ℚ ℝ (d → ℚ)
  padic : ∀ p : S, Tests ℚ ℚ_[p.1] (d → ℚ)

namespace BoxData

variable {S : Finset Nat.Primes} {d : Type}

def cast (x : d → ℤ) : d → ℚ := fun i => x i

variable [Fintype d]

/-- Integral vectors in the weighted box, using dilation parameter s at
infinity in place of s=1, and relaxation e at all places. -/
def box (B : BoxData S d) (H s e : ℝ) : Set (d → ℤ) :=
  {x | ‖x‖ ≤ H ^ (s + e) ∧
    (∀ j, ‖B.real.row j (cast x)‖ ≤ H ^ (s - B.real.wt j + e)) ∧
    ∀ p j, ‖(B.padic p).row j (cast x)‖ ≤ H ^ (-(B.padic p).wt j + e)}

/-- Unperturbed. -/
def points (B : BoxData S d) (H s : ℝ) : Set (d → ℤ) := B.box H s 0

def cost (B : BoxData S d) (W : Submodule ℚ (d → ℚ)) : ℝ :=
  ((B.real.append (Tests.coords ℚ ℝ d)).restrict W).cost +
    ∑ p : S, (((B.padic p).append (Tests.coords ℚ _ d)).restrict W).cost

def DefinedOver (B : BoxData S d) (E : IntermediateField ℚ ℝ)
    (D : ∀ p : S, IntermediateField ℚ ℚ_[p.1]) : Prop :=
  B.real.DefinedOver E ∧ ∀ p, (B.padic p).DefinedOver (D p)

structure Conclusions (B : BoxData S d) : Prop where
  polygon : ∃ γ, IsLowerPolygon B.cost γ ∧
    (∀ s, ∃ W, HasBoxFace cast B.box 1 B.cost γ s W) ∧
    HasBoxMinima cast B.box γ
  only_zero (s : ℝ) : (∀ W : Submodule ℚ (d → ℚ), W ≠ ⊥ → s * finrank ℚ W < B.cost W) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H in atTop, B.box H s δ = {0}

end BoxData

/-- Weighted integral boxes. Use s=1 for cor:boxes. Rank here is stated
over ℚ (equivalently real rank for rational vectors). No sign condition
on weights is necessary. As hypothesis we use the equivalent integer
form of the joint subspace property over ℚ. -/
def IntegralBoxTheorem : Prop :=
  ∀ {S : Finset Nat.Primes} {E : IntermediateField ℚ ℝ}
    {D : ∀ p : S, IntermediateField ℚ ℚ_[p.1]},
    IntegerProduct S E D →
    ∀ {d : Type} [Fintype d] {B : BoxData S d}, B.DefinedOver E D → B.Conclusions

/-! ## Common-rate version (cor:critical) -/

def Tests.rank {K L V : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] (A : Tests K L V) : ℕ :=
  finrank L (Submodule.span L (Set.range A.row))

namespace BoxData

variable {S : Finset Nat.Primes} {d : Type} [Fintype d]

def Uniform (B : BoxData S d) (u : ℝ) : Prop :=
  (∀ j, B.real.wt j = u) ∧ ∀ p j, (B.padic p).wt j = u

def rank (B : BoxData S d) (W : Submodule ℚ (d → ℚ)) : ℕ :=
  (B.real.restrict W).rank + ∑ p : S, ((B.padic p).restrict W).rank

structure Critical (B : BoxData S d) (u : ℝ) : Prop where
  count : ∃ W : Submodule ℚ (d → ℚ),
    IsLargest (fun U => u * B.rank U) 1 W ∧
    HasCount (fun H => B.box H 1) (finrank ℚ W - u * B.rank W)
  below : (∃ W, u * B.rank W < finrank ℚ W) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H in atTop, ∃ x ∈ B.box H 1 (-δ), x ≠ 0
  above : (∀ W : Submodule ℚ (d → ℚ), W ≠ ⊥ → (finrank ℚ W : ℝ) < u * B.rank W) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H in atTop, B.box H 1 δ = {0}

end BoxData

/-- The common-rate box law (cor:critical). The two sides of the
threshold are given here directly by comparing dimension to cost,
rather than taking a maximum of ratios: as ranks are finite-valued,
these are exactly the strict inequalities on u in the paper, including
its infinity convention when a denominator vanishes. -/
def CriticalBoxTheorem : Prop :=
  ∀ {S : Finset Nat.Primes} {E : IntermediateField ℚ ℝ}
    {D : ∀ p : S, IntermediateField ℚ ℚ_[p.1]},
    IntegerProduct S E D →
    ∀ {d : Type} [Fintype d] {B : BoxData S d}, B.DefinedOver E D →
    ∀ {u : ℝ}, 0 < u → B.Uniform u → B.Critical u

end OAI.NumberTheory.Transcendence.CurvePeriods
