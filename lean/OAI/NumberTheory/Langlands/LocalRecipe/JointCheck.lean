module

public import OAI.NumberTheory.Langlands.LocalLaw
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Integrability in the joint law property -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LocalRecipe

open MeasureTheory

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LocalCore (C i)]
variable [Serre.Available.{max u v}] [LocalLimitsKit.{u,v}]
variable (R : LocalRecipe U C)

theorem joint_integrable {n : ℕ} (X : Fin n → R.cat) (f : (Fin n → ℝ) → ℝ)
    (hf : Continuous f) :
    (∀ i, Integrable (fun e => f (fun k => R.scale i e ((X k).rep i))) (R.law i)) ∧
      Integrable (fun e => f (fun k => evlen e (X k))) (evalLaw R.cat) :=
  ⟨fun i => Continuous.integrable_of_hasCompactSupport
      (hf.comp (continuous_pi (fun k => R.continuous_scale i ((X k).rep i))))
      (HasCompactSupport.of_compactSpace _),
    Continuous.integrable_of_hasCompactSupport
      (hf.comp (continuous_pi (fun k => continuous_evlen (X k))))
      (HasCompactSupport.of_compactSpace _)⟩

end OAI.NumberTheory.Langlands.LocalRecipe
