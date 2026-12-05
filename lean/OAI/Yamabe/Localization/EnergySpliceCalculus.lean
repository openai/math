module

public import OAI.Yamabe.Localization.EnergySpliceScalar
public import OAI.Yamabe.Manifolds.Solder.Forms
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Form.ExteriorDerivative
public import OAI.Yamabe.Manifolds.OrthogonalAction.OrientationAction
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import OAI.Yamabe.Manifolds.LaplacianOperators
import OAI.Yamabe.Manifolds.Solder.Basic
import OAI.Yamabe.Manifolds.Solder.Bound
import OAI.Yamabe.Manifolds.FormWedge
import OAI.Yamabe.Manifolds.Form.Pullback
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Manifolds.Orientation.Stokes
import OAI.Yamabe.Manifolds.Solder.Smooth
import OAI.Yamabe.Manifolds.Solder.OrientationRegularity
import OAI.Yamabe.Manifolds.Solder.Integral
import OAI.Yamabe.Manifolds.Solder.Frame
import OAI.Yamabe.Manifolds.LaplacianDivergence
import OAI.Yamabe.Manifolds.Bundle.Bundle

namespace OAI

/-!
# Splicing calculus

The two cutoff lemmas, `Cut.current` for a local defect current
and `Cut.heat` for the global heat quantity, using Stokes and
integration of divergence respectively. The Leibniz rule produces
a controlled error `CurrentProductRule`.

We separate out the local product formula `GradientRule`, supplied in
the final file; this keeps the dependencies on Laplacian calculus
there.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Localization.Energy.Splice

open Manifolds
open MeasureTheory Set Filter Topology
open scoped Yamabe.NormedInstances

venues X E
variable {θ : Solder X E4} {χ b : X → ℝ} {D : ℝ}

/-- Cutoff data used in the splice calculus. -/
public structure Cut (θ : Solder X E4) (χ b : X → ℝ) (D : ℝ) : Prop where
  smooth : Smooth ⊤ χ
  inside : ∀ x ∈ tsupport χ, Inside x
  bound (x : X) : ‖diff χ x ∘L (θ x).inverse‖ ≤ D
  clear (x : X) : b x < 1 → diff χ x = 0

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
/-- If the Leibniz error is bounded by a multiple of the derivative norm,
recover the two slip criteria needed by the scalar calculation. -/
private lemma Cut.slip (cut : Cut θ χ b D) {J R : ℝ} (hR : 0 ≤ R) (hJ : R * D ≤ J)
    (x : X) {k d c : ℝ}
    (le : |c - χ x * d| ≤ R * ‖diff χ x ∘L (θ x).inverse‖ * Real.sqrt k) :
    CurrentProductRule J (b x) (χ x) k d c := by
  constructor
  · exact le.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (cut.bound x) hR).trans hJ) (Real.sqrt_nonneg _))
  intro hb
  rw [cut.clear x hb, ContinuousLinearMap.zero_comp, norm_zero, mul_zero, zero_mul] at le
  exact sub_eq_zero.mp (abs_nonpos_iff.mp le)

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private lemma leibniz_error_le (θ : Solder X E4) (χ : X → ℝ) (α : Form X ℝ 3)
    (x : X) {A k : ℝ} (ha : θ.altNorm α x ≤ A * Real.sqrt k)
    (h : exteriorDerivative (fun y => χ y • α y) x =
      Alternating.scalarWedge (Alternating.of1 (diff χ x)) (α x) + χ x • exteriorDerivative α x) :
    |θ.topScalar (exteriorDerivative (fun y => χ y • α y)) x - χ x * θ.topScalar (exteriorDerivative α) x| ≤
      (16 * A) * ‖diff χ x ∘L (θ x).inverse‖ * Real.sqrt k := by
  let β : Form X ℝ 4 := fun y => Alternating.scalarWedge (Alternating.of1 (diff χ y)) (α y)
  rw [Solder.topScalar, h]
  change |θ.topScalar β x + χ x * θ.topScalar (exteriorDerivative α) x - χ x * θ.topScalar (exteriorDerivative α) x| ≤ _
  rw [add_sub_cancel_right, ← Real.norm_eq_abs, θ.norm_topScalar]
  have hβ := θ.altNorm_scalarWedge_le (fun y => Alternating.of1 (diff χ y)) α x
  rw [θ.altNorm_of1] at hβ
  calc
    _ ≤ _ := hβ
    _ ≤ 2 ^ (1 + 3) * ‖diff χ x ∘L (θ x).inverse‖ * (A * Real.sqrt k) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    _ = _ := by ring

/-! The cutoff of a local current. -/

section
variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [OrthogonalAction G E4]
  [OrthogonalAction.Oriented G E4] {P : Bundle X G}
  [CompactSpace X]

/-- For a global current supported in the interior, the scalar coefficient of
its exterior derivative is an integrable correction of total integral zero. -/
private theorem correction_dr (ht : P.SmoothSolder ⊤ θ)
    (β : Form X ℝ 3) (hb : ((1 : VectorBundle X ℝ).forms 3).SmoothSection ⊤ β)
    (inside : ∀ x ∈ tsupport β, Inside x)
    (hint : ∀ f : X → ℝ, Continuous f → Integrable f θ.metric.volumeMeasure) :
    ZeroIntegralTerm θ.metric.volumeMeasure (θ.topScalar (exteriorDerivative β)) := by
  constructor
  · apply hint
    rw [continuous_iff_continuousAt]
    intro x
    have h : SmoothAt ⊤ (θ.topScalar (exteriorDerivative β)) x :=
      (ht x).smoothWithin_topScalar ((hb x).exteriorDerivative (n := ⊤))
    exact h.continuousAt
  · rcases isEmpty_or_nonempty X with hem | ⟨⟨x⟩⟩
    · exact integral_of_isEmpty
    rw [ht.integral_topScalar]
    exact Orientation.stokes_zero_inside (n := 3) (θ.finrank (ht x).isInvertible) ht.orient
      (hb.of_le le_top) (HasCompactSupport.of_compactSpace _) inside

/-- Extend a current by multiplying by the cutoff, producing a correction. -/
public theorem Cut.current (cut : Cut θ χ b D) (ht : P.SmoothSolder ⊤ θ)
    (hint : ∀ f : X → ℝ, Continuous f → Integrable f θ.metric.volumeMeasure)
    {J A : ℝ} (hA : 0 ≤ A) (hJ : (16 * A) * D ≤ J)
    (k : X → ℝ) (α : Form X ℝ 3)
    (smooth : ∀ x ∈ tsupport χ, ((1 : VectorBundle X ℝ).forms 3).SmoothSectionAt ⊤ α x)
    (norm : ∀ x ∈ tsupport χ, θ.altNorm α x ≤ A * Real.sqrt (k x)) :
    ∃ c : X → ℝ, ZeroIntegralTerm θ.metric.volumeMeasure c ∧
      ∀ x, CurrentProductRule J (b x) (χ x) (k x) (θ.topScalar (exteriorDerivative α) x) (c x) := by
  let β : Form X ℝ 3 := fun x => χ x • α x
  have supp : tsupport β ⊆ tsupport χ := tsupport_smul_subset_left χ α
  have zero {x} (hx : x ∉ tsupport χ) : β =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun hx' => hx (supp hx'))
  have sm : ((1 : VectorBundle X ℝ).forms 3).SmoothSection ⊤ β := by
    intro x
    by_cases hx : x ∈ tsupport χ
    · exact (smooth x hx).smul (cut.smooth x)
    exact Bundle.smoothSectionAt_zero.congr_of_eventuallyEq (zero hx)
  refine ⟨_, correction_dr ht β sm (fun x hx => cut.inside x (supp hx)) hint, ?_⟩
  intro x
  apply cut.slip (by positivity) hJ
  by_cases hx : x ∈ tsupport χ
  · exact leibniz_error_le θ χ α x (norm x hx)
      (exteriorDerivative_smul ((cut.smooth x).of_le le_top) ((smooth x hx).of_le le_top))
  · have zd : exteriorDerivative β x = 0 := (exteriorDerivative_congr (zero hx)).trans (exteriorDerivativeWithin_zero univ x)
    have zc : θ.topScalar (exteriorDerivative β) x = 0 := by rw [Solder.topScalar, zd]; rfl
    rw [zc, image_eq_zero_of_notMem_tsupport hx, zero_mul, sub_zero, abs_zero]
    positivity

end

/-! The cutoff on heat. -/

open TopologicalSpace in
/-- Smooth divergence product formula used here. -/
@[expose] public def GradientRule : Prop :=
  ∀ {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [Space X] [Model X E] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X]
    {g : Riemannian X} {χ f : X → ℝ}, g.SmoothMetric ⊤ → Smooth ⊤ χ → Smooth ⊤ f →
    let Z := fun x => χ x • gradient g f x
    (tangentBundle X).SmoothSection 1 Z ∧ Continuous (divergence g Z) ∧
      ∀ x, divergence g Z x = diff χ x (gradient g f x) + χ x * laplacian g f x

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
/-- Leibniz error control in the heat correction. -/
private theorem slip_grad (cut : Cut θ χ b D) (f : X → ℝ)
    {J A : ℝ} (hA : 0 ≤ A) (hJ : A * D ≤ J)
    {x : X} (hx : (θ x).IsInvertible)
    {k d c : ℝ}
    (df : ‖diff f x ∘L (θ x).inverse‖ ≤ A * Real.sqrt k)
    (hc : c = diff χ x (gradient θ.metric f x) + χ x * d) :
    CurrentProductRule J (b x) (χ x) k d c := by
  apply cut.slip hA hJ
  rw [hc, add_sub_cancel_right, ← Real.norm_eq_abs,
    ← hx.inverse_apply_self (gradient θ.metric f x)]
  have eq : ‖θ x (gradient θ.metric f x)‖ = ‖diff f x ∘L (θ x).inverse‖ :=
    θ.norm_sharp hx _
  rw [← ContinuousLinearMap.comp_apply, mul_comm A, mul_assoc]
  exact ((diff χ x ∘L (θ x).inverse).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (eq.trans_le df) (norm_nonneg _))

variable [CompactSpace X]

public theorem Cut.heat (rule : GradientRule) (cut : Cut θ χ b D) (ht : θ.metric.SmoothMetric ⊤)
    (hi : ∀ x, (θ x).IsInvertible)
    (hint : ∀ f : X → ℝ, Continuous f → Integrable f θ.metric.volumeMeasure)
    {J A : ℝ} (hA : 0 ≤ A) (hJ : A * D ≤ J)
    (k : X → ℝ) {f : X → ℝ} (hf : Smooth ⊤ f)
    (df : ∀ x, ‖diff f x ∘L (θ x).inverse‖ ≤ A * Real.sqrt (k x)) :
    ∃ c : X → ℝ, ZeroIntegralTerm θ.metric.volumeMeasure c ∧
      ∀ x, CurrentProductRule J (b x) (χ x) (k x) (laplacian θ.metric f x) (c x) := by
  let Y := gradient θ.metric f
  let Z := fun x => χ x • Y x
  obtain ⟨hZ, hc, hd⟩ := rule ht cut.smooth hf
  have supp : tsupport Z ⊆ tsupport χ := tsupport_smul_subset_left χ Y
  refine ⟨divergence θ.metric Z, ⟨hint _ hc, ?_⟩, ?_⟩
  · apply integral_divergence_eq_zero (ht.of_le le_top) hZ (HasCompactSupport.of_compactSpace _)
    exact fun x hx => image_eq_zero_of_notMem_tsupport (f := Z)
      (fun h => hx (cut.inside x (supp h)))
  exact fun x => slip_grad cut f hA hJ (hi x) (df x) (hd x)

end Yamabe.Localization.Energy.Splice

end

end OAI
