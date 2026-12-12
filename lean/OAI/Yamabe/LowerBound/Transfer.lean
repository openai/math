module

public import OAI.Yamabe.LowerBound.ScalarCost
import OAI.Yamabe.MetricCollapse.VanishingCost
import OAI.Yamabe.MetricCollapse.SmoothMetrics
import OAI.Yamabe.MetricCollapse.Pullback
import OAI.Yamabe.Manifolds.Riemannian.ScalarCurvature
import OAI.Yamabe.Manifolds.Density.MetricMeasure
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.Bundle.Bundle

/-!
The integrated scalar curvature bound persists when the contribution of a modified region
tends to zero.
-/

namespace OAI

noncomputable section

open Filter MeasureTheory Set Topology

namespace Yamabe.LowerBound

open MetricCollapse Manifolds
open scoped Yamabe.NormedInstances

venues X E
venues Y F

-- First, transport the cost.

/-- Cost of the region in Y is cost on the local model X, if the metrics match. -/
public theorem scalarCost_image {g : Riemannian X} {h : Riemannian Y}
    (hh : h.SmoothMetric ⊤) {u : Set X} (hu : IsOpen u) {f : X → Y}
    (la : ∀ x ∈ u, LocalDiffeomorphismAt ⊤ f x) (inj : InjOn f u) (eq : EqOn g (h.pull f) u) :
    scalarCost h (f '' u) = scalarCost g u := by
  rcases u.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [scalarCost]
  have la1 (x) (hx : x ∈ u) : LocalDiffeomorphismAt 1 f x := (la x hx).of_le le_top
  have cov : ChangeOfVariables g.volumeMeasure h.volumeMeasure f u (fun _ => 1) := by
    refine Riemannian.cov_isometry (la1 _ hx₀).diffEquiv.toLinearEquiv.finrank_eq
      (uniqueDiffOnLeaves_of_isOpen hu) hu.measurableSet (fun x hx => (la1 x hx).smoothAt.smoothWithin) inj ?_
    intro x hx
    rw [eq hx]
    conv_rhs => rw [Riemannian.pullWithin, diffWithin_of_mem _ (hu.mem_nhds hx)]
    rfl
  rw [scalarCost, scalarCost, cov.integral_image]
  refine setIntegral_congr_fun hu.measurableSet fun x hx => ?_
  have he := eq.eventuallyEq_of_mem (hu.mem_nhds hx)
  rw [one_smul, Riemannian.scalar_congr he,
    Riemannian.scalar_pull ((la x hx).smoothAt.of_le le_top) ⟨(la1 x hx).diffEquiv, rfl⟩
      ((hh _).of_le le_top)]

-- Gluing bounds on compact venues.

variable [CompactSpace X] [CompactSpace Y]

private theorem integrable_scalar_sq {g : Riemannian X} (hg : g.SmoothMetric ⊤) :
    Integrable (fun x => g.scalar x ^ 2) g.volumeMeasure := by
  have := hg.isLocallyFiniteMeasure
  have hc : Continuous g.scalar := (hg.smooth_scalar ⊤).continuous
  exact (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

public theorem scalarCost_union {g : Riemannian X} (hg : g.SmoothMetric ⊤)
    {u v : Set X} (dis : Disjoint u v) (hv : MeasurableSet v) :
    scalarCost g (u ∪ v) = scalarCost g u + scalarCost g v :=
  setIntegral_union dis hv (integrable_scalar_sq hg).integrableOn (integrable_scalar_sq hg).integrableOn

private theorem scalarCost_le {g : Riemannian X} (hg : g.SmoothMetric ⊤) (u : Set X) :
    scalarCost g u ≤ scalarCost g univ := by
  rw [scalarCost, scalarCost, setIntegral_univ]
  exact setIntegral_le_integral (integrable_scalar_sq hg) (.of_forall fun _ => sq_nonneg _)

public theorem HasCostBound.of_open {s : FamilyField X} (hs : RegularFamily s) {u : Set X}
    (hu : IsOpen u)
    (hot : ∀ x ∉ u, DecomposableAt s x True)
    (bound : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, scalarCost (s.metric n) u ≤ 128 * Real.pi ^ 2 + ε) :
    HasCostBound s := by
  refine ⟨hs, fun ε hε => ?_⟩
  have van : Tendsto (fun n => scalarCost (s.metric n) uᶜ) atTop (𝓝 0) :=
    hs.tendsto_integral_scalar_sq hu.isClosed_compl.isCompact hot
  filter_upwards [bound _ (half_pos hε), van.eventually (ge_mem_nhds (half_pos hε))]
    with n hun hcn
  rw [← union_compl_self u,
    scalarCost_union (hs.regular_metric n) disjoint_compl_right hu.measurableSet.compl]
  exact (add_le_add hun hcn).trans_eq (by rw [add_assoc, add_halves])

/-- The main region of Y uses geometry from X; the rest collapses away. -/
public theorem HasCostBound.transfer {s : FamilyField X} (hs : HasCostBound s) {t : FamilyField Y}
    (j : Y → X) (u : Set Y) (hu : IsOpen u)
    (la : ∀ y ∈ u, LocalDiffeomorphismAt ⊤ j y)
    (inj : InjOn j u)
    (eq : EqOn t (s.pull j) u)
    (rest : ∀ y ∉ u, InitiallyPositive (t y) ∧ DecomposableAt t y True) :
    HasCostBound t := by
  have reg : RegularFamily t := by
    intro y
    by_cases hy : y ∈ u
    · refine ⟨?_, ?_⟩
      · rw [eq hy]
        exact (FamilyField.initiallyPositive_pull_iff (la y hy)).mpr (hs.regular.initiallyPositive _)
      · refine ((hs.regular.decomposableAt _).pull (la y hy)).congr ?_
        exact eq.eventuallyEq_of_mem (hu.mem_nhds hy)
    · exact ⟨(rest y hy).1, (rest y hy).2.mono False.elim⟩
  refine HasCostBound.of_open reg hu (fun y hy => (rest y hy).2) fun ε hε => ?_
  filter_upwards [hs.bound ε hε] with n hn
  have sm := hs.regular.regular_metric n
  have iso : EqOn (t.metric n) ((s.metric n).pull j) u := by
    intro y hy
    rw [← s.metric_pull (la y hy)]
    exact congrArg (fun q => CometricFamily.metric q n) (eq hy)
  rw [← scalarCost_image sm hu la inj iso]
  exact (scalarCost_le sm _).trans hn

end Yamabe.LowerBound

end

end OAI
