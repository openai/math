module

public import OAI.Yamabe.Monopole.EquationPullbackDef
public import OAI.Yamabe.Monopole.Operator
public import OAI.Yamabe.Manifolds.LaplacianOperators
public import OAI.Yamabe.NormedInstances.Basic

namespace OAI

/-!
The augmented monopole equation couples the spinor and gauge connection to a field in an
associated bundle. The additional field satisfies a covariant Laplace equation with a smooth
right-hand side.
-/

@[expose] public section
noncomputable section

set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

namespace Yamabe.Uhlenbeck
open Monopole Manifolds Set

structure AugmentedEquation (X : Type) [TopologicalSpace X] [Space X] {E : Type} [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Type) extends Equation X where
  add : X → Spinor × W → EquationFiber × W

namespace AugmentedEquation

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Type}

theorem ext {q q' : AugmentedEquation X W} (he : q.toEquation = q'.toEquation) (ha : q.add = q'.add) :
    q = q' := by
  cases q; cases q'; congr

variable [FiniteDimensional ℝ E]
variable [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- Input representation of the extra terms. -/
abbrev source (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)) := SpinGaugeGroup.pos.prodGL ρ

/-- Representation for the extra terms, equivalently for the residual. -/
abbrev target (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)) := SpinGaugeGroup.out.prodGL ρ

/-- Smoothness, equivariance and validity on a subset.
Bundle goodness and openness are separate. -/
structure RegularBackgroundOn (P : Bundle X SO4) (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W))
    (q : AugmentedEquation X W) (s : Set X) : Prop where
  equation : q.toEquation.RegularBackgroundOn P s
  add : Prescription.SmoothEquivariantOn P (source ρ) (target ρ) q.add s

/-- Global validity. -/
abbrev RegularBackground (P : Bundle X SO4) (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W))
    (q : AugmentedEquation X W) : Prop := q.RegularBackgroundOn P ρ univ

/-- Left minus right side of the augmented system. -/
def res (B : Bundle X SpinGaugeGroup) (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W))
    (q : AugmentedEquation X W) (z : Configuration X) (y : X → W) (x : X) : EquationFiber × W :=
  (q.toEquation.operator B z x, (B.push ρ).laplacian q.metric (Connection.push ρ (q.conn z.A)) y x)
    - q.add x (z.v x, y x)

/-- A solution on an open set. Assume separately equation validity,
openness, compatibility of rotation bundles. -/
structure Solves (B : Bundle X SpinGaugeGroup) (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W))
    (q : AugmentedEquation X W) (z : Configuration X) (y : X → W) (s : Set X) : Prop where
  b : B.RegularOn ⊤ s
  conf : B.SmoothConfigOn ⊤ z s
  aux : (B.push ρ).SmoothSectionOn ⊤ y s
  zero : ∀ x ∈ s, q.res B ρ z y x = 0

/-- Restrict a family of equations to a parameter value. -/
def slice {L : Type} [TopologicalSpace L] (p : Param L)
    (q : AugmentedEquation (Param L × X) W) : AugmentedEquation X W where
  toEquation := q.toEquation.slice p
  add x := q.add (p,x)

/-- A non-augmented equation as an augmented equation, with trivial
representation on the extra field. -/
def plain (q : Equation X) : AugmentedEquation X ℝ where
  toEquation := q
  add := 0

variable {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Pull an equation along a base map. -/
def pull (f : X → Y) (q : AugmentedEquation Y W) : AugmentedEquation X W where
  toEquation := q.toEquation.pull f
  add := q.add ∘ f

/-- Transport to a different rotation bundle, along a bundle isomorphism. -/
def frame (P Q : Bundle X SO4) (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)) (u : X → SO4)
    (q : AugmentedEquation X W) : AugmentedEquation X W where
  toEquation := q.toEquation.frame P Q u
  add x := Prescription.rotate (source ρ) (target ρ) (u x) (q.add x)

end AugmentedEquation

end Yamabe.Uhlenbeck

end

end

end OAI
