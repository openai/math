module

public import OAI.Yamabe.Dirac.LeviCivitaDef
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import OAI.Yamabe.Manifolds.LaplacianOperators
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.Yamabe.Dirac.Weitzenbock
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Riemannian.Compatibility
import OAI.Yamabe.Manifolds.LaplacianProduct
import OAI.Yamabe.Manifolds.LaplacianRegularity
import OAI.Yamabe.Manifolds.Density.MetricMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace OAI

/-!
# Bochner argument (without boundary hypothesis)

Use the scalar Laplacian, in sign convention div grad, on squared length.
If the manifold has boundary we need the integral over the manifold of
this Laplacian to be nonpositive; on the cigar this hypothesis will stem
from the boundary conditions.
-/

set_option autoImplicit false
public section
namespace Yamabe.Dirac.CliffordAction.Kernel
open Manifolds MeasureTheory Filter
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venues X F

variable [CompactSpace X]
variable {K : Type} [Group K] [TopologicalSpace K] [Space K] [LieGroup K]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

variable {rot : K →G (E ≃L[ℝ] E)} (r : CliffordAction rot S T) {θ : Solder X E}
    {P : Bundle X K} {A : Connection X K} {u : X → S}

local notation "sqU" => (fun x => r.g (u x) (u x))
local notation "Q" => P.push r.ρ
local notation "B" => Connection.push r.ρ A
local notation "dU" => Bundle.covariantDerivative Q B u

include r in
omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [FiniteDimensional ℝ S] [FiniteDimensional
    ℝ T] [LieGroup K] [FiniteDimensional ℝ E] in
theorem metric_one (hθ : Solder.Regular (P.push rot) ⊤ θ) :
    θ.metric.SmoothMetric 1 :=
  Bundle.SmoothFiberMetric.of_le (fun x => rw_metric r.adj.orth (hθ x)) le_top

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [CompactSpace X] [LieGroup K] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ S] [FiniteDimensional ℝ T] in
private theorem fiber (P : Bundle X K) {n : ℕ∞} :
    (P.push r.ρ).SmoothFiberMetric n (fun _ => r.g) :=
  fun x => Bundle.smoothFiberMetricWithin_of_invariant r.adj.gram (.of_forall fun y => r.adj.iso (P.frame x y))

omit [FiniteDimensional ℝ F] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [CompactSpace X] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ T] [RegularModel X ⊤] in
private theorem par (P : Bundle X K) (A : Connection X K) :
    (P.push r.ρ).gram.covariantDerivative (VectorConnection.gram (Connection.push r.ρ A)) (fun _ => r.g) = 0 :=
  P.covariantDerivativeWithin_gram_equiv A r.ρ Set.univ _ r.adj.iso

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [CompactSpace X] [LieGroup K] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ S] [FiniteDimensional ℝ T] in
theorem sm_sq (hu : (P.push r.ρ).SmoothSection 2 u) : Smooth 2 sqU :=
  ((fiber r P).smoothSection.clm_apply hu).clm_apply hu

variable (hP : P.Regular ⊤)
    (hθ : Solder.Regular (P.push rot) ⊤ θ)
    (hA : P.SmoothConnection ⊤ A)
    (hlc : LeviCivitaCompatible rot θ P A)
    (hu : (P.push r.ρ).SmoothSection 2 u)
    (hD : r.operator θ P A u = 0)
include hP hu

omit [FiniteDimensional ℝ F] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [CompactSpace X] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ T] in
theorem diff_sq (x : X) :
    Manifolds.diff sqU x = (2 : ℝ) • (r.g (u x) ∘L dU x) :=
  Bundle.diff_pair_self (((hP.push r.ρ).of_le le_top) x)
    ((fiber r P) x).1 r.adj.gram (congrFun (par r P A) x)
    (hu.of_le (by decide) x)

local notation "Ru" =>
  (fun x => r.curvatureTerm (Alternating.pull (ContinuousLinearMap.inverse (θ x)) (P.curvature A x)) (u x))

include hθ hA hlc hD

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [CompactSpace X] in
private theorem lap_u (x : X) : (Q).laplacian θ.metric B u x = Ru x := by
  have h := r.weitzenbock hP hθ hA hlc (hu x)
  have h0 : r.neg θ P A 0 = 0 := operatorWithin_zero
  rw [hD, h0, Pi.zero_apply] at h
  exact neg_add_eq_zero.mp h.symm

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [CompactSpace X] in
private theorem lap_sq (x : X) :
    laplacian θ.metric sqU x = 2 * (r.g (u x) (Ru x) +
      Gram.hom (θ.metric x) r.g (dU x) (dU x)) := by
  have hB : (Q).SmoothConnection 1 B := (hA.of_le le_top).push r.ρ (hP.of_le le_top)
  rw [← lap_u r hP hθ hA hlc hu hD]
  exact Bundle.laplacian_pair_self (((hP.push r.ρ).of_le le_top) x) (hB x)
    ((fiber r P) x) (EventuallyEq.of_eq (par r P A)) (hu x)

theorem bochner_lap
    (hR : ∀ x, 0 ≤ r.g (u x) (Ru x))
    (hs : (∫ x, laplacian θ.metric sqU x ∂θ.metric.volumeMeasure) ≤ 0) :
    dU = 0 ∧ ∀ x, r.g (u x) (Ru x) = 0 := by
  have hg := metric_one r hθ
  have ht x := (hg.isGram x).hom r.adj.gram
  have hc : Continuous (laplacian θ.metric sqU) :=
    (Smooth.laplacian (n := 0) hg (sm_sq r hu)).continuous
  have hn : 0 ≤ laplacian θ.metric sqU := by
    intro x
    rw [lap_sq r hP hθ hA hlc hu hD]
    exact mul_nonneg zero_le_two (add_nonneg (hR x) ((ht x).nonneg _))
  have hz (x : X) : laplacian θ.metric sqU x = 0 := by
    have := Riemannian.SmoothMetric.isLocallyFiniteMeasure hg
    have := Riemannian.SmoothMetric.isOpenPosMeasure hg
    exact of_not_not fun h => hs.not_gt
      (hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _) hn h)
  have hz' (x : X) : r.g (u x) (Ru x) = 0 ∧ dU x = 0 := by
    specialize hz x
    rw [lap_sq r hP hθ hA hlc hu hD, mul_eq_zero, or_iff_right two_ne_zero,
      add_eq_zero_iff_of_nonneg (hR x) ((ht x).nonneg _), (ht x).self_eq_zero] at hz
    exact hz
  exact ⟨funext (fun x => (hz' x).2), fun x => (hz' x).1⟩

end Yamabe.Dirac.CliffordAction.Kernel

end

end OAI
