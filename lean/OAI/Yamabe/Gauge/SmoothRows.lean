module
public import OAI.Yamabe.Gauge.InteriorRegularity
public import OAI.Yamabe.Gauge.OrbitRegularization
public import OAI.Yamabe.Gauge.FredholmAugmentation

namespace OAI

public noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances
namespace Yamabe.Gauge.Regularity
open Manifolds Sobolev Monopole Filter Topology

sobModels X E
variable [CompactSpace X]
  {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)] {m : ℕ} [HighOrder m]
  {q : Equation X} {A : Connection X AdjointGaugeGroup}

/-- The smooth subspace of the row target. -/
@[expose] def smoothRows (B : Bundle X SpinGaugeGroup) (m : ℕ) : Submodule ℝ (B.gaugeAlgebraBundle.SobolevSections m) where
  carrier := {y | B.gaugeAlgebraBundle.SmoothSection ⊤ y.val}
  zero_mem' := Bundle.smoothSection_zero
  add_mem' := fun h k => Bundle.SmoothSection.add h k
  smul_mem' := fun t _ h => Bundle.SmoothSection.const_smul h t

include E in
theorem dense_rows (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)] (m : ℕ) [HighOrder m] :
    Dense (smoothRows B m : Set (B.gaugeAlgebraBundle.SobolevSections m)) :=
  Bundle.dense_smoothSection (Fact.out (p := B.Regular ⊤)).gaugeAlgebraBundle

theorem row_mem (hq : q.RegularBackground B.rotationBundle)
    (hA : B.adjointGaugeBundle.SmoothConnection ⊤ A)
    {x : ConfigurationSpace B (m+1)} (hx : B.SmoothConfig ⊤ (configuration x)) :
    Row B q.solderForm A m x ∈ smoothRows B m := by
  have hB : B.Regular ⊤ := Fact.out
  have hs : B.configDifferences.SmoothSection ⊤ x.val := by
    simpa [config_eq] using hx.sub (xSm_referenceConfig B)
  change B.gaugeAlgebraBundle.SmoothSection ⊤ (Row B q.solderForm A m x).val
  rw [show (Row B q.solderForm A m x).val = row B q.solderForm A x.val from funext (Row_apply hB (solder hq) hA x)]
  exact fun p => (isOp_row hB (solder hq) hA).smooth (hs p)

theorem zero_act (hq : q.RegularBackground B.rotationBundle) {x : ConfigurationSpace B (m+1)}
    (hx : monopoleMap B q m x = 0)
    (g : SobolevGaugeGroup B (m+2)) :
    monopoleMap B q m ((configurationAction B (m+1)).act g x) = 0 := by
  rw [Q_act B m hq, hx, map_zero]

end Yamabe.Gauge.Regularity

end

end OAI
