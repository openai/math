module

public import OAI.Yamabe.Gauge.ConfigurationAction
public import Mathlib.Topology.Homotopy.Contractible
import OAI.Yamabe.Gauge.ContractibleComplement
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.Bundle.GlobalSections
import OAI.Yamabe.Manifolds.BumpExistence

namespace OAI

public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Gauge
open Manifolds Sobolev Monopole TopologicalSpace

sobModels X E
variable [CompactSpace X]
  (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)] (m : ℕ) [HighOrder m]

section

open Set Topology

private noncomputable def spinorEvaluation
    (L : Spinor →L[ℝ] Spinor) (x : X) : ConfigurationSpace B m →L[ℝ] Spinor :=
  (L.comp (ContinuousLinearMap.snd ℝ (E →L[ℝ] GaugeAlgebra) Spinor)).comp (HilbertSections.eval x)

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Fact (B.Regular ⊤)] [HighOrder m] in
private theorem eval_isOpen (L : Spinor →L[ℝ] Spinor) :
    IsOpen {z : ConfigurationSpace B m | ∃ x, L ((configuration z).v x) ≠ 0} := by
  rw [ofPred_exists]
  exact isOpen_iUnion (fun x => isOpen_ne_fun
    (spinorEvaluation B m L x).continuous continuous_const)

private theorem eval_stable (L : Spinor →L[ℝ] Spinor)
    (h : ∀ g v, L (SpinGaugeGroup.pos g v) = SpinGaugeGroup.pos g (L v)) :
    (configurationAction B m).Stable {z | ∃ x, L ((configuration z).v x) ≠ 0} := by
  rintro g z ⟨x, hx⟩
  use x
  rw [config_configurationAction_act]
  change L (SpinGaugeGroup.pos (g.val x) ((configuration z).v x)) ≠ 0
  rw [h]
  exact (map_ne_zero_iff _ (SpinGaugeGroup.pos (g.val x)).injective).mpr hx

private theorem eval_spike (L : Spinor →L[ℝ] Spinor)
    (v : Spinor) (hv : L v ≠ 0) (x : X) (u : Set X) (hu : u ∈ 𝓝 x) :
    ∃ z, spinorEvaluation B m L x z ≠ 0 ∧ ∀ y ∉ u, spinorEvaluation B m L y z = 0 := by
  have hB : B.Regular ⊤ := Fact.out
  obtain ⟨s, hs, hx, hsupp⟩ := (hB.configDifferences x).exists_smoothSection_eq (0, v) hu
  refine ⟨⟨s, hs.sob hB.configDifferences⟩, ?_, fun y hy => ?_⟩
  · change L (s x).2 ≠ 0
    rw [hx]
    exact hv
  · change L (s y).2 = 0
    have hsy : s y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hsupp h))
    rw [hsy, Prod.snd_zero, map_zero]

end

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Fact (B.Regular ⊤)] [HighOrder m] in
theorem isOpen_trilinearLocus : IsOpen (trilinearLocus B m) :=
  eval_isOpen B m Spinor.tri

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Fact (B.Regular ⊤)] [HighOrder m] in
theorem isOpen_freeLocus : IsOpen (freeLocus B m) :=
  (isOpen_trilinearLocus B m).inter (eval_isOpen B m Spinor.charged)

theorem stable_trilinearLocus : (configurationAction B m).Stable (trilinearLocus B m) :=
  eval_stable B m Spinor.tri SpinGaugeGroup.tri_pos

theorem stable_freeLocus : (configurationAction B m).Stable (freeLocus B m) :=
  fun g _ h =>
    ⟨stable_trilinearLocus B m g h.1,
      eval_stable B m Spinor.charged SpinGaugeGroup.charged_pos g h.2⟩

theorem contractibleSpace_freeLocus [Infinite X] :
    ContractibleSpace (freeLocus B m) := by
  have hB : B.Regular ⊤ := Fact.out
  have : SecondCountableTopology (ConfigurationSpace B m) := Bundle.secondCountableTopology_H m hB.configDifferences
  let v := Spinor.mk (fun _ => 1)
  have ht : Spinor.tri v ≠ 0 := fun h => by
    simpa [v] using congrArg (fun a : Spinor => a (.inl (0,0,0))) h
  have hc : Spinor.charged v ≠ 0 := fun h => by
    simpa [v] using congrArg (fun a : Spinor => a (.inr (0,0,0))) h
  exact contractible_two_eval (spinorEvaluation B m Spinor.tri) (spinorEvaluation B m Spinor.charged)
    (fun _ => Iff.rfl) (eval_spike B m Spinor.tri v ht)
    (eval_spike B m Spinor.charged v hc) (isOpen_freeLocus B m)

end Yamabe.Gauge

end
end OAI

namespace OAI

public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Gauge
open Manifolds Sobolev Monopole

sobModels X E
variable [CompactSpace X]
  (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)] (m : ℕ) [HighOrder m]

end Yamabe.Gauge

end

end OAI
