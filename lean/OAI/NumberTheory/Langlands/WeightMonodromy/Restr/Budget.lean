module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram
public import OAI.NumberTheory.Langlands.GField.Restrict
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Arithmetic budgets

The budget for restriction diagrams with label field K.
Normal estimate, and a second estimate useful on very narrow bands.
Normal allows a sublabel field to decrease the discriminant term.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

open Real

namespace Budget

variable {K : GField}

/-- Quantitative bounds to use one of the budget estimates. -/
structure Fits (C L H d T w : ℝ) (J : Band K.G) (M R : ℝ) : Prop where
  threshold : C ≤ R
  anchor : L ≤ R
  cap : M ≤ exp R
  nonneg : 0 ≤ M
  pieces : J.PiecesLE (exp M)
  width : H ≤ w * exp R
  height : d + T ≤ w * exp J.right * exp R

/-- Mask coarse w.r.t. a subfield with log-root-discriminant bound. -/
def Coarse (J : Band K.G) (M : ℝ) : Prop :=
  ∃ F : GField, ∃ h : F ≤ K, log (NumberField.rootDiscr F) ≤ M ∧
    ∃ I : Band F.G, J = I.comap (GField.res h)

def normal {G : Type} (C w : ℝ) (J : Band G) (M R : ℝ) : ℝ :=
  C * (w ^ 2 * exp J.right * (M + R ^ 8))

def tiny {G : Type} (C d w : ℝ) (J : Band G) (M R : ℝ) : ℝ :=
  C * (w ^ 2 * exp J.right * (exp (-R) + (M + R) * J.span) + d * w * (M + R))

/-- Arithmetic budget, with absolute C and log anchor L. -/
def arith (K : GField) (C L : ℝ) : Budget K.G :=
  fun H d T w J e => ∃ M R, Fits C L H d T w J M R ∧
    ((Coarse J M ∧ normal C w J M R = e) ∨
     (log (NumberField.rootDiscr K) ≤ M ∧ tiny C d w J M R = e))

end Budget

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
