module

public import OAI.Yamabe.Localization.EnergyDensity

namespace OAI

/-!
# Regularity facts about the energy densities
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.Localization.Energy
open Manifolds Monopole
open MeasureTheory Set Filter Topology
open scoped Yamabe.NormedInstances

venues X E

structure RegularDensities (b : HybridGeometry X) (q : Equation X) (B : Bundle X SpinGaugeGroup)
    (z : Configuration X) : Prop where
  chi : Continuous b.energyCutoff
  spin : Continuous (fun x => ‖z.v x‖)
  sd : Continuous (fun x => ‖q.Fplus B z.A x‖)
  asd : Continuous (fun x => ‖q.Fminus B z.A x‖)
  kineticDensity : Continuous (q.kineticDensity B z)
  regularOrbitDensity : Continuous (Energy.regularOrbitDensity b q z)
  orbitDistanceDensity : Continuous (Energy.orbitDistanceDensity b q z)
  actionDensity : Continuous (Energy.actionDensity b q B z)
  integrable : ∀ {f : X → ℝ}, Continuous f → Integrable f q.metric.volumeMeasure
  transition {r : X → ℝ} (ρ : ℝ) :
    Measurable r → (∀ x, r x ∈ Icc (0 : ℝ) 1) →
    Integrable (Energy.transitionDensity b q z r ρ) q.metric.volumeMeasure

end Yamabe.Localization.Energy

end

end OAI
