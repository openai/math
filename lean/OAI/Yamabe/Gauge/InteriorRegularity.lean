module
public import OAI.Yamabe.Gauge.SobolevAugmentation
public import OAI.Yamabe.Gauge.SobolevEquation
public import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
public import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
public import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
public import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Elliptic.FredholmTheory
import OAI.Yamabe.Manifolds.Bundle.SobolevFamilies
import OAI.Yamabe.Manifolds.Thickness
import OAI.Yamabe.Manifolds.Bundle.SmoothConnections

namespace OAI

/-!
# Interior regularity after gauge fixing

When the principal operator applied to a weak solution has the same regularity as
the solution itself, ellipticity improving the regularity by one would allow a
bootstrap. For us ellipticity is restored by *augmenting* the operator with a
gauge fixing row. Thus when that row of a weak solution is smooth, we get interior
smoothness. We use regularity in the interior because our compact manifolds can
have boundary.

This file has variants for solutions to the linearized equation, and for smoother
RHS on closed manifolds.
-/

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

/-- Interior H^k. -/
private abbrev LocalSobolev {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : VectorBundle X F) (k : ℕ) (u : X → F) :=
  ∀ p, Inside p → V.MixedSection ⊤ k (fun _ : ℝ => u) 0 p

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Fact (B.Regular ⊤)] in
/-- Smooth background terms from a valid equation. -/
theorem solder (hq : q.RegularBackground B.rotationBundle) :
    B.rotationBundle.SmoothSolder ⊤ q.solderForm :=
  fun x => hq.solder x trivial

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Fact (B.Regular ⊤)] in
theorem cfam_const {T : Type} [TopologicalSpace T] [Space T]
    (hA : B.adjointGaugeBundle.SmoothConnection ⊤ A) :
    B.adjointGaugeBundle.ConnectionFamily ⊤ (fun _ : T => A) :=
  fun _ x => Bundle.ConnectionFamilyWithin.const (hA x)

omit [DimensionLEFour E] [CompactSpace X] in
theorem ref_smooth (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)] :
    B.adjointGaugeBundle.SmoothConnection ⊤ B.adjointGaugeBundle.defaultConn :=
  (xSm_referenceConfig B).A

variable (hq : q.RegularBackground B.rotationBundle) (hA : B.adjointGaugeBundle.SmoothConnection ⊤ A)
include hq hA

private theorem vector_boot (y : ConfigurationSpace B (m+1))
    (hr : B.gaugeAlgebraBundle.SmoothSection ⊤ (Row B q.solderForm A m y).val)
    (hl : ∀ n ≥ m, LocalSobolev B.configDifferences (n+1) y.val →
      LocalSobolev B.equationTarget (n+1) (principalOp B q.solderForm A y.val)) :
    ∀ p, Inside p → B.configDifferences.SmoothSectionAt ⊤ y.val p := by
  have hB : B.Regular ⊤ := Fact.out
  have hcfg := hB.configDifferences
  have hr' : B.gaugeAlgebraBundle.SmoothSection ⊤ (row B q.solderForm A y.val) := by
    have : (Row B q.solderForm A m y).val = row B q.solderForm A y.val :=
      funext (Row_apply hB (solder hq) hA y)
    rwa [← this]

  -- Elliptic bootstrap.
  have h (n : ℕ) (hn : m ≤ n) : LocalSobolev B.configDifferences (n+1) y.val := by
    induction n, hn using Nat.le_induction with
    | base =>
      exact fun p _ => (Bundle.sob_iff hcfg).mp y.property p
    | succ n hn ih =>
      have : HighOrder n := ⟨(high_order m).trans hn⟩
      intro p hp
      have haug := isOp_augmentedOperator hB (solder hq) hA
      refine haug.regularity_local (m := n) hcfg (hB.equationTarget.sum hB.gaugeAlgebraBundle) hp
        (fun ξ hξ => (bijective_augmentedSymbol (solder hq) p ξ hξ).1)
        (ih p hp) ?_
      exact (hl n hn ih p hp).prodMk ((Bundle.sob_iff hB.gaugeAlgebraBundle).mp (hr'.sob hB.gaugeAlgebraBundle) p)

  -- Interior H^k at all high orders implies C^∞.
  have hs : B.configDifferences.SmoothSectionOn ⊤ y.val {p | Inside p} := by
    refine (Bundle.smoothSectionOn_top hcfg.regularOn).mpr ?_
    intro k p hp
    exact ((h (m + k + 3) (by omega) p hp).right (r := k) (by omega)).smoothSectionWithin
  exact fun _ hp => hs.smoothSectionAt (isOpen_inside.mem_nhds hp)

private theorem nonlinear_boot (y : ConfigurationSpace B (m+1))
    (hr : B.gaugeAlgebraBundle.SmoothSection ⊤ (Row B q.solderForm A m y).val)
    (hl : ∀ n ≥ m, LocalSobolev B.configDifferences (n+1) y.val →
      LocalSobolev B.equationTarget (n+1) (q.operator B (configuration y))) :
    ∀ p, Inside p → B.SmoothConfigAt ⊤ (configuration y) p := by
  have hB : B.Regular ⊤ := Fact.out
  simp only [config_eq]
  refine fun p hp => (xSm_referenceConfig B p).add (vector_boot hq hA y hr ?_ p hp)
  intro n hn hy z hz
  have : HighOrder n := ⟨(high_order m).trans hn⟩
  rw [show principalOp B q.solderForm A y.val = q.operator B (configuration y) - lowerOrder B q A y.val by
    rw [lowerOrder, config_eq, sub_sub_cancel]]
  exact (hl n hn hy z hz).sub
    (mixedSection_rest B _ (hq.regularFamily_aux hB.rotationBundle) (cfam_const hA) (hy z hz))

/-- Nonlinear bootstrap, boundary allowed. -/
theorem exact_boot {y : ConfigurationSpace B (m+1)}
    (hy : monopoleMap B q m y = 0)
    (hr : B.gaugeAlgebraBundle.SmoothSection ⊤ (Row B q.solderForm A m y).val) :
    ∀ p, Inside p → B.SmoothConfigAt ⊤ (configuration y) p := by
  refine nonlinear_boot hq hA y hr ?_
  intro n hn _ p _
  have : HighOrder n := ⟨(high_order m).trans hn⟩
  rw [(Q_eq_zero_iff B m hq y).mp hy]
  exact Bundle.MixedSectionWithin.zero

variable [Boundaryless X]

/-- Nonlinear bootstrap with smoother RHS. -/
theorem closed_boot (y : ConfigurationSpace B (m+1))
    (hr : B.gaugeAlgebraBundle.SmoothSection ⊤ (Row B q.solderForm A m y).val)
    (hl : ∀ n ≥ m, SobolevConfig B (n+1) (configuration y) → B.equationTarget.SobolevSection (n+1) (q.operator B (configuration y))) :
    B.SmoothConfig ⊤ (configuration y) := by
  have hB : B.Regular ⊤ := Fact.out
  refine fun p => nonlinear_boot hq hA y hr ?_ p (Boundaryless.inside p)
  intro n hn hy z _
  have : HighOrder n := ⟨(high_order m).trans hn⟩
  refine (Bundle.sob_iff hB.equationTarget).mp (hl n hn ?_) z
  rw [SobolevConfig, configDifference_config]
  exact (Bundle.sob_iff hB.configDifferences).mpr fun w => hy w (Boundaryless.inside w)

/-- Linear bootstrap at a smooth configuration. -/
theorem lin_boot {c : Configuration X} (hc : B.SmoothConfig ⊤ c) (y : ConfigurationSpace B (m+1))
    (hr : B.gaugeAlgebraBundle.SmoothSection ⊤ (Row B q.solderForm A m y).val)
    (hy : q.linearization B c y.val = 0) :
    B.configDifferences.SmoothSection ⊤ y.val := by
  have hB : B.Regular ⊤ := Fact.out
  refine fun p => vector_boot hq hA y hr ?_ p (Boundaryless.inside p)
  intro n hn h z hz
  have : HighOrder n := ⟨(high_order m).trans hn⟩
  have hc' : B.MixedConfig ⊤ (n+1) (fun _ : ℝ => c) 0 z :=
    sobolevConfig_iff.mp (sobolevConfig_of_xSm hc) z
  rw [show principalOp B q.solderForm A y.val =
      -(q.linearization B c y.val - principalOp B q.solderForm A y.val) by rw [hy, zero_sub, neg_neg]]
  exact (mixedSection_lin_sub_principal B _ (hq.regularFamily_aux hB.rotationBundle) (cfam_const hA)
    hc' (h z hz)).neg

end Yamabe.Gauge.Regularity

end

end OAI
