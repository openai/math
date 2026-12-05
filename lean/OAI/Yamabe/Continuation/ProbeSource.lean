module
public import OAI.Yamabe.Continuation.EvaluatedProbes
public import OAI.Yamabe.Gauge.Configuration
import OAI.Yamabe.Manifolds.Bundle.NonlinearMaps

namespace OAI

public section
noncomputable section

namespace Yamabe.Continuation.ResolventProbe
open Manifolds Monopole Gauge
open scoped Yamabe.NormedInstances
set_option autoImplicit false
set_option maxSynthPendingDepth 8

variable {X : Type} [TopologicalSpace X] [Space X] [Model X (Rn 4)]
variable {P : Bundle X SO4}

/-- Multiplication of sources by a smooth scalar. -/
def Source.mul (σ : Source P) {a : X → ℝ} (ha : Smooth ⊤ a) : Source P where
  seeds := σ.seeds
  finish := {
    f := fun x y => a x • σ.finish.f x y
    regular_output := {
      eqv := by
        intro x hx g y
        dsimp only
        rw [σ.finish.regular_output.eqv x hx g y, map_smul]
      smooth := fun x hx => (σ.finish.regular_output.smooth x hx).smul_left (ha x)
    }
    vanish := by
      intro x y h
      rw [σ.finish.vanish x y h, smul_zero]
    large := by
      obtain ⟨M, hM⟩ := σ.finish.large
      refine ⟨M, fun x y hy => ?_⟩
      rw [hM x y hy, smul_zero]
  }

theorem Source.mul_eval (σ : Source P) {a : X → ℝ} (ha : Smooth ⊤ a)
    (q : Equation X) (B : Bundle X SpinGaugeGroup) (c : Configuration X) (y : X) :
    (σ.mul ha).eval q B c y = a y • σ.eval q B c y := by rfl

/-- Source as perturbation on Sobolev configuration space. -/
@[expose]
def Source.configurationOperator (σ : Source P) (q : Equation X) (B : Bundle X SpinGaugeGroup) (m : ℕ)
    (x : ConfigurationSpace B (m+1)) : OutputSpace B m :=
  B.equationTarget.toSobolev m (σ.eval q B (configuration x))

end Yamabe.Continuation.ResolventProbe

end

end

end OAI
