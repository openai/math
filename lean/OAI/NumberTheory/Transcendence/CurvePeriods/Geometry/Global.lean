module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Marks
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Box

/-! # Adelic systems of tests and the polygon theorem

Shared definitions and proof-independent statements for paper 6
(thm:polygon and prop:adelic-count). For the polygon and counting
conventions see `Geometry.Box`. In particular, all minima and slope
indices start at **zero**.

We use natural logs and scale weights via exp. Dividing our logarithmic
heights, logarithmic minima **and time t** by log 2 gives the paper's
notation exactly; slopes and limits are unaffected.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Filter Module
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K]

/-- A system of local weighted tests, spanning at each marked place. -/
structure TestSystem (S : Marks K) (d : Type) where
  test : ∀ v : S, Tests K v.val.Completion (d → K)
  spans : ∀ v, (test v).Spans

namespace TestSystem

variable {S : Marks K} {d : Type} (A : TestSystem S d)

def DefinedOver (E : LocalCoeff S) : Prop :=
  ∀ v, (A.test v).DefinedOver (E v)

/-- Determinant cost of an arbitrary K-subspace. -/
def cost (W : Submodule K (d → K)) : ℝ :=
  ∑ v : S, v.val.weight * ((A.test v).restrict W).cost

/-- Local norm: the moving max on S, ordinary max elsewhere. -/
def mag (t : ℝ) (v : Place K) (x : d → K) : ℝ :=
  if h : v ∈ S then (A.test ⟨v,h⟩).mag t x else supNormAt v x

/-- Cost (moving height) of a line. -/
def ht (t : ℝ) (x : d → K) : ℝ :=
  ∑ᶠ v : Place K, v.weight * Real.log (A.mag t v x)

/-- Space spanned by vectors of line cost ≤ r. -/
def low (t r : ℝ) : Submodule K (d → K) :=
  Submodule.span K {x | A.ht t x ≤ r}

/-- (i+1)st log minimum. -/
def minimum (t : ℝ) (i : ℕ) : ℝ :=
  sInf {r | i < finrank K (A.low t r)}

variable [Fintype d]

/-- Basis realizing the minima, in order. -/
def Realizes (t : ℝ) (b : Basis (Fin (Fintype.card d)) K (d → K)) : Prop :=
  ∀ i, A.ht t (b i) = A.minimum t i.val

def HasLimits (γ : ℕ → ℝ) : Prop :=
  ∀ i < Fintype.card d,
    Tendsto (fun t => A.minimum t i / t) atTop (𝓝 (γ i))

def Converges : Prop := ∃ γ, A.HasLimits γ

/-- Generic bound for escaping sequences. The liminf conclusion
is given by the equivalent eventual inequalities. -/
def Generic : Prop :=
  ∀ (t : ℕ → ℝ), Tendsto t atTop atTop →
    ∀ x : ℕ → d → K, (∀ᶠ n in atTop, x n ≠ 0) → Escapes K x atTop →
      ∀ s < A.cost ⊤ / Fintype.card d,
        ∀ᶠ n in atTop, s ≤ A.ht (t n) (x n) / t n

/-- Polygon and vertex conclusions for a system. -/
structure PolygonConclusions (γ : ℕ → ℝ) : Prop extends IsLowerPolygon A.cost γ where
  vertex {g} : IsVertex (Fintype.card d) γ g →
    ∃ W : Submodule K (d → K), finrank K W = g ∧ A.cost W = ordinate γ g ∧
      (∀ U : Submodule K (d → K), finrank K U = g →
        A.cost U = ordinate γ g → U = W) ∧
      ∀ᶠ t in atTop, ∀ b, A.Realizes t b →
        Submodule.span K (b '' {i | i.val < g}) = W

/-- The set of lattice points in the box. Here H = exp t.
In terms of the paper's notation, `box H s 0` =
Λ ∩ exp(st) B, and `box H s e` adds a factor exp(et)
in all marked row bounds. -/
def box (H s e : ℝ) : Set (d → K) :=
  {x | ∀ v, A.mag (Real.log H) v x ≤
    if v.IsInf then H ^ (s + e) else if v ∈ S then H ^ e else 1}

/-- Stable low span (indeed independent of time once in the
interior of the gap). -/
structure StableHull (s : ℝ) (W : Submodule K (d → K)) : Prop where
  upper : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in atTop, A.low t ((s + ε) * t) ≤ W
  lower (s' : ℝ) : s < s' → ∀ᶠ t in atTop, W ≤ A.low t (s' * t)

/-- Face conclusions. `StableHull.upper` in particular gives containment
for lines of cost up to st+o(t). The linear margin here handles rowwise
`H^{o(1)}` perturbations since even relaxing all row bounds by `H^c`
can only reduce costs by `c*t` times the fixed sum of marked local weights
(place weights v.weight). -/
structure FaceConclusions (γ : ℕ → ℝ) (s : ℝ)
    (W : Submodule K (d → K)) : Prop where
  boxFace : HasBoxFace id A.box (finrank ℚ K) A.cost γ s W
  stable : A.StableHull s W

end TestSystem

def AllGeneric {S : Marks K} (E : LocalCoeff S) : Prop :=
  ∀ (d : Type) [Fintype d] (A : TestSystem S d), A.DefinedOver E → A.Generic

def AllConverge {S : Marks K} (E : LocalCoeff S) : Prop :=
  ∀ (d : Type) [Fintype d] (A : TestSystem S d), A.DefinedOver E → A.Converges

/-- thm:polygon. Includes that minima are actually attained in order,
for clarity. -/
structure PolygonTheorem : Prop where
  equivs {K : Type} [Field K] [NumberField K] {S : Marks K} (E : LocalCoeff S) :
    (JointSubspace S E ↔ AllGeneric E) ∧ (AllGeneric E ↔ AllConverge E)
  individual {K : Type} [Field K] [NumberField K] {S : Marks K}
    {d : Type} [Fintype d] (A : TestSystem S d) (γ) :
    A.HasLimits γ → A.PolygonConclusions γ
  realizes {K : Type} [Field K] [NumberField K] {S : Marks K}
    {d : Type} [Fintype d] (A : TestSystem S d) (t : ℝ) :
    ∃ b, A.Realizes t b
  attained {K : Type} [Field K] [NumberField K] {S : Marks K}
    {d : Type} [Fintype d] (A : TestSystem S d) (t : ℝ) (i : ℕ) (hi : i < Fintype.card d) :
    IsLeast {r | i < finrank K (A.low t r)} (A.minimum t i)

/-- prop:adelic-count. -/
def AdelicBoxTheorem : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {S : Marks K} {E : LocalCoeff S},
  JointSubspace S E →
  ∀ {d : Type} [Fintype d] (A : TestSystem S d), A.DefinedOver E →
    ∃ γ, A.HasLimits γ ∧ A.PolygonConclusions γ ∧
      (∀ s, ∃ W, A.FaceConclusions γ s W) ∧
      HasBoxMinima id A.box γ

/-! ## Square systems for the proof -/

/-- Special case where at every marked place the family of rows is a basis,
indexed by the same type as the coordinates. -/
structure BasisSystem (S : Marks K) (d : Type) where
  matrix : ∀ v : S, Matrix d d v.val.Completion
  wt : S → d → ℝ
  li : ∀ v : S, LinearIndependent v.val.Completion (matrix v).row

@[implicit_reducible]
def BasisSystem.toTest {S : Marks K} {d : Type} [Finite d]
    (B : BasisSystem S d) : TestSystem S d where
  test v := Tests.ofMatrix K (B.matrix v) (B.wt v)
  spans v := Tests.ofMatrix_spans K (B.li v) _

end OAI.NumberTheory.Transcendence.CurvePeriods
