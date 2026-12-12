module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.ApproximationScale
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AlgebraicGraphs
public import OAI.Analysis.Nash.AlgebraicGerms
public import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Sheets
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Topology.GDelta.Basic

/-!
# Approximation by algebraic comparison sheets

The sheets lie on a connected analytic graph whose coordinates are
algebraic over the selected parameters. The fine and coarse local
sections approach the base tuple with bounds on degrees, coefficients
and radii.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Filter Topology Metric MvPolynomial OAI.Analysis.Nash

variable {ι : Type} [Fintype ι]

/-- Fine and coarse sheets on a connected algebraic graph, along scales. -/
structure ComparisonApproximation (x : ι → ℂ) where
  ai : AlgebraicIndependent ℚ x
  scale : ApproximationScale ℕ
  m : ℕ
  idx : Fin m → ι
  inj : Function.Injective idx
  Z : ℕ → Set (ι → ℂ)
  algebraicGraph (n) : IsConnectedAlgebraicGraph idx (Z n)
  approach (U) (h : U ∈ 𝓝 x) : ∀ᶠ n in scale.u, Z n ⊆ U
  H : ℕ → ℕ
  hH (n) : 2 ≤ H n
  small : scale.Subpower (fun n => (H n : ℝ))
  ξ : ℝ
  hξ : ξ ∈ Set.Ioo (0 : ℝ) 1
  R : ℝ
  hR : 1 ≤ R
  r : ℕ → ℝ
  w : ℕ → (Fin m → ℂ) → ι → ℂ
  sheet (n) : Schanuel.PolynomialGap.OnSheet x idx (scale.k n) (H n) ξ R (r n) (w n)
  incl (n) : Set.MapsTo (w n) (ball (x ∘ idx) (r n)) (Z n)
  root (n) (i : ι) :
    ∃ P : MvPolynomial (Option (Fin m)) ℤ,
      P.totalDegree ≤ H n ∧ (∀ j, ‖P.coeff j‖ ≤ Real.exp (H n)) ∧
      ∀ b ∈ Z n, aeval (fun j => Option.elim j (b i) (b ∘ idx)) P = 0 ∧
        aeval (fun j => Option.elim j (b i) (b ∘ idx)) (pderiv none P) ≠ 0
  coarse (n) : ∃ (c : Fin m → ℂ) (f : (Fin m → ℂ) → ι → ℂ),
    AnalyticOnNhd ℂ f (ball c (Real.exp (-(H n : ℝ)))) ∧
      ∀ y ∈ ball c (Real.exp (-(H n : ℝ))), f y ∈ Z n ∧ f y ∘ idx = y

variable {x : ι → ℂ} in
/-- Fine sheet as a set of points (image of the section). -/
def ComparisonApproximation.fine (a : ComparisonApproximation x) (n : ℕ) : Set (ι → ℂ) :=
  a.w n '' ball (x ∘ a.idx) (a.r n)

variable {x : ι → ℂ} in
/-- Fine center over x's selected coordinates. -/
def ComparisonApproximation.center (a : ComparisonApproximation x) (n : ℕ) : ι → ℂ :=
  a.w n (x ∘ a.idx)

/-- Desired existence interface. Empty anchors allow any AI base. -/
class ComparisonApproximations : Prop where
  has {ι : Type} [Fintype ι] {x : ι → ℂ} (hx : AlgebraicIndependent ℚ x) :
    Nonempty (ComparisonApproximation x)
  anchor (d : Type) [Fintype d] : ∃ S ∈ residual (d → ℂ),
    ∀ {ι : Type} [Fintype ι] {x : ι → ℂ} (_hx : AlgebraicIndependent ℚ x) (j : d ↪ ι),
      x ∘ j ∈ S → ∃ a : ComparisonApproximation x, Set.range j ⊆ Set.range a.idx

end OAI.NumberTheory.Transcendence.IteratedPeriods
