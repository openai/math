module

public import OAI.Yamabe.Index.SplitNormalization
public import OAI.Yamabe.RoundSphere.TopologicalSphere
public import OAI.Yamabe.Fredholm.ClosedEquations
public import OAI.Yamabe.Clutching.ChargeLattice
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Continuation.FixedDegree
public import OAI.Yamabe.Continuation.MatterSign
import OAI.Yamabe.Index.AffineChargeFormula
import OAI.Yamabe.Index.FixedIndex
import OAI.Yamabe.Index.GaugeIndex
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Index.OrientationSign
import OAI.Yamabe.Index.FramedPositivity
import OAI.Yamabe.Fredholm.MonopoleCount
import OAI.Yamabe.RoundSphere.BundleClassification
import OAI.Yamabe.Manifolds.Bundle.Basic

/-!
# Index formulas on topological four-spheres

Relative excision gives full and circle-fixed index slopes of −2k₀ − 12k₁ + 4k₂ and 4(k₀ + k₁ +
k₂). If the full index vanishes at charge (−1, −1, −1), its constant term is −10. The zero-charge
estimate then bounds the fixed constant term above by −4. We also obtain integrality and
orientability at the target charge.
-/

namespace OAI

set_option maxSynthPendingDepth 8

namespace Yamabe.Index

open Manifolds Monopole RoundSphere Clutching Fredholm Gauge Continuation.PerturbedEquations
open scoped Yamabe.NormedInstances

venue X E4
variable [CompactSpace X] [Boundaryless X]
  {B : Bundle X SpinGaugeGroup} {q : Equation X}

public theorem splitIndexNormalized_of_target (ht : TopologicalSphere X)
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hk : charge q.solderForm.orient B.adjointGaugeBundle = target)
    (hi : Fredholm.monopoleIndex q B = 0) :
    SplitIndexNormalized B.rotationBundle q.solderForm.orient := by
  have e := (index_formula_of_splitCharge ht hB hq).1
  have h : fullSlope target = 10 := by norm_num only [fullSlope, target_some]
  rw [hi, Int.cast_zero, hk, h] at e
  unfold SplitIndexNormalized
  linear_combination e

public theorem index_on_topologicalSphere (ht : TopologicalSphere X)
    (hi : SplitIndexNormalized B.rotationBundle q.solderForm.orient)
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle) :
    let k := charge q.solderForm.orient B.adjointGaugeBundle
    (monopoleIndex q B : ℝ) = -10 - 2 * k (some 0) - 12 * k (some 1) + 4 * k (some 2) := by
  dsimp only
  rw [(index_formula_of_splitCharge ht hB hq).1, hi, fullSlope]
  ring

public theorem pair_index_on_topologicalSphere (ht : TopologicalSphere X)
    (hi : SplitIndexNormalized B.rotationBundle q.solderForm.orient)
    [Fact (B.Regular ⊤)] (hq : q.RegularBackground B.rotationBundle)
    (m : ℕ) [Sobolev.HighOrder m] :
    let k := charge q.solderForm.orient B.adjointGaugeBundle
    ((Degree.linearization (configurationAction B (m + 1)) (monopoleMap B q m) 0).index : ℝ) =
      -10 - 2 * k (some 0) - 12 * k (some 1) + 4 * k (some 2) := by
  have hB : B.Regular ⊤ := Fact.out
  rw [pair_index_bridge hq m, ← index_bridge hB hq]
  exact index_on_topologicalSphere ht hi hB hq

public theorem fixed_index_le_on_topologicalSphere (ht : TopologicalSphere X)
    (hi : SplitIndexNormalized B.rotationBundle q.solderForm.orient)
    [Fact (B.Regular ⊤)] (hq : q.RegularBackground B.rotationBundle)
    (m : ℕ) [Sobolev.HighOrder m] :
    let k := charge q.solderForm.orient B.adjointGaugeBundle
    ((fixedPair (cfgSign B (m + 1)) (eqSign B m)
        (Degree.linearization (configurationAction B (m + 1)) (monopoleMap B q m) 0)).index : ℝ) ≤
      -4 + 4 * (k (some 0) + k (some 1) + k (some 2)) := by
  have hB : B.Regular ⊤ := Fact.out
  have h := (index_formula_of_splitCharge ht hB hq).2
  rw [hi, show -(2 / 5) * (10 : ℝ) = -4 by norm_num] at h
  rw [ChargeFormula.fixed_bridge hq m]
  exact h

/-! ## Gauge orientation on a topological sphere -/

omit [MeasurableSpace X] [BorelSpace X] in
/-- Apply the punctured-framing criterion for gauge positivity. -/
public theorem gauge_preservesOrientation_on_topologicalSphere (ht : TopologicalSphere X)
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    {g : X → SpinGaugeGroup} (hg : B.Gauge B ⊤ g) :
    Fredholm.PreservesOrientation q B g := by
  have := ht.nontrivial
  have := ht.simplyConnected
  have := ht.locallyPathConnected
  exact preservesOrientation_of_sectionAction_char hB hq hg
    (GaugeSign.chi_gaugeAutomorphism_eq_one_of_frames (fun x => ht.frame_compl x hB.regularOn) hg)

public theorem integral_on_topologicalSphere (ht : TopologicalSphere X)
    (hi : SplitIndexNormalized B.rotationBundle q.solderForm.orient)
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hk : charge q.solderForm.orient B.adjointGaugeBundle = target)
    (S : Set (X → SpinGaugeGroup)) :
    Fredholm.HasIntegralCount q B S := by
  refine ⟨?_, fun _ hg _ => gauge_preservesOrientation_on_topologicalSphere ht hB hq hg⟩
  suffices (Fredholm.monopoleIndex q B : ℝ) = 0 by exact_mod_cast this
  rw [index_on_topologicalSphere ht hi hB hq, hk]
  norm_num only [target_some]

omit [MeasurableSpace X] [BorelSpace X] in
public theorem orientable_on_topologicalSphere (ht : TopologicalSphere X)
    [hB : Fact (B.Regular ⊤)] (hq : q.RegularBackground B.rotationBundle) :
    Degree.Orientable (configurationAction B (gaugeOrder + 1)) (outputRepresentation B gaugeOrder) (monopoleMap B q gaugeOrder) :=
  Fredholm.orientable_of_preservesOrientation hq (fun _ hg => gauge_preservesOrientation_on_topologicalSphere ht hB.out hq hg)

end Yamabe.Index

end OAI
