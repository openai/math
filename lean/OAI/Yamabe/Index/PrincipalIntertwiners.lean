module

public import OAI.Yamabe.Gauge.AugmentedEquation
public import OAI.Yamabe.Index.SymmetryOperators

/-!
# Intertwining the principal symbols of a gauge pair

The orbit symbol tensors the gauge parameter with minus the covector. The equation symbol acts on
connection variations by evaluation and on spinors by quaternion multiplication.
-/

namespace OAI

public section

set_option maxSynthPendingDepth 8

namespace Yamabe.Index.GaugeSign
open Manifolds Monopole Gauge
open scoped Yamabe.NormedInstances

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B : Bundle X SpinGaugeGroup}

private theorem equation_symbol_apply (θ : Solder X E4) (x : X) (ξ : E →L[ℝ] ℝ) :
    ∃ (e : Fin 3 → E), ∃ q,
      (∀ u i, (principalSymbol θ x ξ u).1 i = u.1 (e i)) ∧
      (∀ u, (principalSymbol θ x ξ u).2 = Spinor.scalar q u.2) := by
  let z := (Gram.std E4).inverse (ξ ∘L (θ x).inverse)
  refine ⟨fun i => (θ x).inverse (AntiSelfDual.complexStructure i z), E4.quat z, ?_, ?_⟩
  · intro u i
    exact AntiSelfDual.symbol_fst z (domainIdentification θ x u).1 i
  · intro u
    exact Spinor.cliff_apply z u.2

theorem intertwines_equation_symbol (θ : Solder X E4)
    {p : X → SymbolAction} (hp : IsSymbolSymmetry B p) (x : X) (ξ : E →L[ℝ] ℝ) (u : ConfigurationFiber X) :
    principalSymbol θ x ξ (configurationAction p x u) =
      outputAction p x (principalSymbol θ x ξ u) := by
  obtain ⟨e, q, h₁, h₂⟩ := equation_symbol_apply θ x ξ
  apply Prod.ext
  · apply DualityComponents.ext
    intro i
    change _ = (p x).1 ((principalSymbol θ x ξ u).1 i)
    rw [h₁, h₁]
    rfl
  · change _ = (p x).2 (principalSymbol θ x ξ u).2
    rw [h₂, h₂]
    exact congrArg (fun c : Spinor →L[ℝ] Spinor => c u.2) (hp.comm x q).symm.eq

theorem intertwines_orbit_symbol (p : X → SymbolAction) (x : X) (ξ : E →L[ℝ] ℝ) (v : GaugeAlgebra) :
    orbitSymbol x ξ ((p x).1 v) = configurationAction p x (orbitSymbol x ξ v) := by
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro w
    change - (ξ w • (p x).1 v) = (p x).1 (- (ξ w • v))
    rw [map_neg, map_smul]
  · exact (map_zero (p x).2).symm

end Yamabe.Index.GaugeSign

end

end OAI
