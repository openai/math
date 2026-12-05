module

public import OAI.Yamabe.Gauge.SobolevGroup
public import OAI.Yamabe.Sobolev.Domain

namespace OAI

/-!
# Group and Lie group laws for Sobolev gauges
-/

@[expose] public section
noncomputable section

namespace Yamabe.Gauge.SobolevGaugeGroup
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Sobolev
open Filter Topology
open scoped Yamabe.NormedInstances

variable {X : Type} [TopologicalSpace X] [Space X]

/-- Local logarithm, via pointwise logarithm. -/
def logField {B : Bundle X SpinGaugeGroup} {m : ℕ} (g : SobolevGaugeGroup B m) :
    B.gaugeAlgebraBundle.SobolevSections m :=
  B.gaugeAlgebraBundle.toSobolev m (fun x => (Lie.log SpinGaugeGroup (g x)).2)

/-- Internal specification: enough facts that `SobolevGaugeGroup` is a Lie group. -/
structure LieGroupLaws (B : Bundle X SpinGaugeGroup) (m : ℕ) : Prop where
  one : SobolevGauge B m 1
  mul (g h : SobolevGaugeGroup B m) : SobolevGauge B m (g.val * h.val)
  inv (g : SobolevGaugeGroup B m) : SobolevGauge B m g.val⁻¹
  exp (ξ : B.gaugeAlgebraBundle.SobolevSections m) : SobolevGauge B m (fun x => Lie.exp SpinGaugeGroup (0, ξ x))

  smooth_mul : Smooth ⊤ (fun p : SobolevGaugeGroup B m × SobolevGaugeGroup B m => mk _ (mul p.1 p.2))
  smooth_inv : Smooth ⊤ (fun g => mk _ (inv g))
  smooth_exp : Smooth ⊤ (fun ξ => mk _ (exp ξ))

  smoothAt_log : SmoothAt ⊤ logField (mk _ one)
  log_exp : ∀ᶠ ξ in 𝓝 0, logField (mk _ (exp ξ)) = ξ
  exp_log : ∀ᶠ g in 𝓝 (mk _ one), mk _ (exp (logField g)) = g

  smooth_eval (x : X) : Smooth ⊤ (fun g : SobolevGaugeGroup B m => g x)
  matrix_closed : IsClosedEmbedding (matrix : SobolevGaugeGroup B m → _)
  second : SecondCountableTopology (SobolevGaugeGroup B m)

end Yamabe.Gauge.SobolevGaugeGroup

end

end

end OAI
