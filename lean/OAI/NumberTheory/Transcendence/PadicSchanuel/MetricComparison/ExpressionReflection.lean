module

public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Approximation
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.Reflection

/-!
# Distance comparison for arithmetic expressions

Comparison on polynomial expressions supplies the distance profiles used to extend the result to admissible states.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation Circuit Pairing

variable {p : Plan} {f : SelectedScales p}

def expressionDistance [Sound] [HasCellAction] {w : Waist p} (s : p.P) (θ : f.I → Phases) {X : Rack}
    (g : PairedOperator f X) (x : Expr f w X)
    (h : PairedOperator f X) (y : Expr f w X) (i : f.I) : ℝ :=
  dist (run (g.arch i) (x.sample i s (θ i))) (run (h.arch i) (y.sample i s (θ i)))

abbrev ExpressionReflection [Sound] [HasCellAction] (P : OperatorAdmissibility f) (w : Waist p) (s : p.P) (θ : f.I → Phases)
    (X : Rack) :=
  Reflection.{1} P X (Expr f w X) (fun _ => True) (expressionDistance s θ)

def ExpressionDistanceComparison (P : OperatorAdmissibility f) (w : Waist p) (s : p.P) (θ : f.I → Phases) : Prop :=
  ∀ [Sound] [HasCellAction], ∀ X, p.Sized X → Nonempty (ExpressionReflection P w s θ X)

end OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison
