module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Piece
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Local payment inequality

The local payment conclusion in terms of a loss and a charge. Used
for the winding cost estimate, and also separately in Papers 7 & 9.

Here the age functions are nonnegative, bounded, nondecreasing and
Lipschitz. They may differ per label.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections ProbabilityTheory _root_.MeasureTheory

variable {R : Arith} [R.Coherent]
  {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [DiscreteMeasurableSpace G] [BorelSpace G]
  [Fintype G]
  (X Y : R.Bundle)
  (slot : Profile G → X.Cut)
  (M : G → Score2 Y.Cut)
  (loss : (U : R.Bundle) → (G → U.Cut) → ℝ)
  (charge : (X.tensor Y).Cut → ℝ)
  {b : ℝ}

/-- Scalar slot tuple. -/
def same (I : FBand b) (a : G → ℝ) (β : G) : X.Cut := slot (stamp I β (a β))

/-- Eligibility of age functions `f`, bounded by scalar ages `a`. -/
structure Eligible (I : FBand b) (w L : ℝ) (a : G → ℝ) (f : G → ℝ → ℝ) : Prop where
  mass : ∑ β, (stamp I β (a β)).mass ≤ w
  nonneg (β t) : 0 ≤ f β t
  le (β t) : f β t ≤ a β
  mono (β) : Monotone (f β)
  lip (β) {s t} (h : s ≤ t) : I.upper * (f β t - f β s) ≤ L * (t - s)

/-- Payment conclusion for one set of age functions and one band. -/
structure Pays (I : FBand b) (f : G → ℝ → ℝ) : Prop where
  zero (β) : charge (pieces X Y slot I f M β) = 0
  integrable : Integrable (fun t => loss X (same X slot I (fun β => f β t))) (gaussianReal 0 1)
  pays : ∫ t, loss X (same X slot I (fun β => f β t)) ∂(gaussianReal 0 1) ≤
    loss (X.tensor Y) (pieces X Y slot I f M) + charge (⨆ β, pieces X Y slot I f M β)

/-- Payment conclusion at a given pitch and parameters `w L`. -/
def Paying (P w L : ℝ) : Prop :=
  ∀ {b : ℝ} (I : FBand b), I.len ≤ P →
    ∀ {a f}, Eligible I w L a f → Pays X Y slot M loss charge I f

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
