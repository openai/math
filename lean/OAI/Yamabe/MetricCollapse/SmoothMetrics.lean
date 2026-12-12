module

public import OAI.Yamabe.MetricCollapse.Pullback
public import OAI.Yamabe.MetricCollapse.LocalDecomposition
public import OAI.Yamabe.MetricCollapse.Positivity
public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric
import OAI.Yamabe.Manifolds.BundleTangentFrame
import OAI.Yamabe.Manifolds.BundleLinearEquiv
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Riemannian.Regularity

/-!
Positive initial data and a local cometric decomposition give a smooth family of metrics.
-/

namespace OAI

set_option maxSynthPendingDepth 8

public section

namespace Yamabe.MetricCollapse

open Manifolds Filter Topology
open scoped Yamabe.NormedInstances

variable {X Y E F : Type}
  [TopologicalSpace X] [Space X] [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [Space Y] [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p q : Prop} {x : X}

namespace LocalDecomposition

variable {s : FamilyField E} {z : E} {V : Submodule ℝ E}
  [FiniteDimensional ℝ E]

lemma regularAt (hs : LocalDecomposition V s z p) (hh : InitiallyPositive (s z)) (N : ℕ) :
    (s.metric N).SmoothMetricAt ⊤ z := by
  unfold Riemannian.SmoothMetricAt
  rw [tangentBundle_self]
  refine ⟨?_, ?_⟩
  · exact (hs.smoothAt N 1).clm_inverse (hs.positiveDefinite hh N).isInvertible
  · rw [Set.insert_eq_of_mem (Set.mem_univ _), nhdsWithin_univ]
    filter_upwards [hs.eventually, hs.eventually_initiallyPositive hh] with _ hy hard
    exact (hy.positiveDefinite hard N).metric

end LocalDecomposition

variable {s : FamilyField X}

namespace DecomposableAt

/-- Introduce via a chart. Specify `(z := ...)` and/or `(f := ...)` if needed
for unification of the point `f z`. -/
lemma mk [FiniteDimensional ℝ F] {f : F → X} {z : F} {V : Submodule ℝ F}
    (hf : LocalDiffeomorphismAt ⊤ f z) (hs : LocalDecomposition V (s.pull f) z p) :
    DecomposableAt s (f z) p :=
  ⟨F, _, _, inferInstance, f, z, V, rfl, hf, hs⟩

lemma congr (hs : DecomposableAt s x p) {r : FamilyField X} (he : r =ᶠ[𝓝 x] s) :
    DecomposableAt r x p := by
  obtain ⟨G, _, _, _, f, z, V, rfl, hf, hs⟩ := hs
  exact mk hf (hs.transfer (FamilyField.pull_congr he hf.continuousAt) id)

lemma mono (hs : DecomposableAt s x p) (hq : q → p) :
    DecomposableAt s x q := by
  obtain ⟨G, _, _, _, f, z, V, rfl, hf, hs⟩ := hs
  exact mk hf (hs.transfer .rfl hq)

lemma eventually (hs : DecomposableAt s x p) :
    ∀ᶠ y in 𝓝 x, DecomposableAt s y p := by
  obtain ⟨G, _, _, _, f, z, V, rfl, hf, hs⟩ := hs
  rw [← hf.map_nhds_eq, eventually_map]
  filter_upwards [hf.eventually, hs.eventually] with _ hf hs
  exact mk hf hs

lemma freeze (hs : DecomposableAt s x p) :
    DecomposableAt s.freeze x False := by
  obtain ⟨G, _, _, _, f, z, V, rfl, hf, hs⟩ := hs
  exact mk hf (hs.freeze le_rfl)

variable [RegularModel X ⊤] [RegularModel Y ⊤]

lemma cross (hs : DecomposableAt s x p) {r : FamilyField Y} {y : Y} (hr : DecomposableAt r y q) :
    DecomposableAt (s.cross r) (x, y) (p ∨ q) := by
  obtain ⟨G, _, _, _, f, z, V, rfl, hf, hs⟩ := hs
  obtain ⟨H, _, _, _, g, u, W, rfl, hg, hr⟩ := hr
  exact mk (z := (z, u)) (hf.prodMap hg)
    ((hs.cross hr).transfer (s.pull_cross_eventually r hf hg) id)

section Pull
variable {r : FamilyField Y} {f : X → Y}

lemma of_pull (hr : DecomposableAt (r.pull f) x p) (hf : LocalDiffeomorphismAt ⊤ f x) :
    DecomposableAt r (f x) p := by
  obtain ⟨G, _, _, _, g, z, V, rfl, hg, hr⟩ := hr
  exact mk (z := z) (hf.comp hg) (hr.transfer (r.pull_comp_eventually hf hg) id)

lemma pull (hr : DecomposableAt r (f x) p) (hf : LocalDiffeomorphismAt ⊤ f x) :
    DecomposableAt (r.pull f) x p := by
  obtain ⟨g, hg⟩ := hf
  rw [← hg.eq]
  exact (hr.congr (r.pull_inv hg.symm)).of_pull hg.symm.localDiffeomorphismAt

lemma pull_iff (hf : LocalDiffeomorphismAt ⊤ f x) :
    DecomposableAt (r.pull f) x p ↔ DecomposableAt r (f x) p :=
  ⟨fun h => h.of_pull hf, fun h => h.pull hf⟩

end Pull

lemma positiveSemidefinite (hs : DecomposableAt s x p) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (s x N t).PositiveSemidefinite := by
  obtain ⟨G, _, _, _, f, z, V, rfl, hf, hs⟩ := hs
  rw [← s.push_pull hf]
  exact (hs.positiveSemidefinite N ht).push _

lemma eval_zero (hs : DecomposableAt s x p) (N : ℕ) : s x N 0 = 0 := by
  obtain ⟨G, _, _, _, f, z, V, rfl, hf, hs⟩ := hs
  rw [← s.push_pull hf, CometricFamily.push, hs.eval_zero N, Cometric.push_zero]

lemma scaling (hs : DecomposableAt s x p) (t : ℝ) : s x 0 t = t • s x 0 1 := by
  obtain ⟨G, _, _, _, f, z, V, rfl, hf, hs⟩ := hs
  rw [← s.push_pull hf, CometricFamily.push, hs.initial_scaling t, Cometric.push_smul]
  rfl

lemma positiveDefinite (hs : DecomposableAt s x p) (hh : InitiallyPositive (s x)) (N : ℕ) :
    (s x N 1).PositiveDefinite := by
  obtain ⟨G, _, _, _, f, z, V, rfl, hf, hs⟩ := hs
  rw [← s.push_pull hf]
  exact (hs.positiveDefinite ((FamilyField.initiallyPositive_pull_iff hf).mpr hh) N).push (isInvertible_differential hf)

lemma eventually_initiallyPositive (hs : DecomposableAt s x p) (hh : InitiallyPositive (s x)) :
    ∀ᶠ y in 𝓝 x, InitiallyPositive (s y) := by
  obtain ⟨G, _, _, _, f, z, V, rfl, hf, hs⟩ := hs
  rw [← hf.map_nhds_eq, eventually_map]
  have hh' := hs.eventually_initiallyPositive ((FamilyField.initiallyPositive_pull_iff hf).mpr hh)
  filter_upwards [hh', hf.eventually] with _ hh hf
  exact (FamilyField.initiallyPositive_pull_iff hf).mp hh

lemma regularAt [FiniteDimensional ℝ E] (hs : DecomposableAt s x p)
    (hh : InitiallyPositive (s x)) (N : ℕ) :
    (s.metric N).SmoothMetricAt ⊤ x := by
  obtain ⟨G, _, _, _, f, z, V, rfl, hf, hs⟩ := hs
  have hra := hs.regularAt ((FamilyField.initiallyPositive_pull_iff hf).mpr hh) N
  obtain ⟨g, hg⟩ := hf
  have hra' : ((s.pull f).metric N).SmoothMetricAt ⊤ (g (f z)) := by rwa [hg.eq]
  have h := hg.symm.localDiffeomorphismAt
  apply (hra'.pullRiem (h.smoothAt.of_le le_top) (isInvertible_differential h).injective).congr_of_eventuallyEq_insert
  rw [Set.insert_eq_of_mem (Set.mem_univ _), nhdsWithin_univ]
  refine .trans ?_ ((s.pull f).metric_pull_eventually h N)
  filter_upwards [s.pull_inv hg.symm] with _ e
  rw [FamilyField.metric_apply, FamilyField.metric_apply, e]

end DecomposableAt

lemma LocalDecomposition.decomposableAt [FiniteDimensional ℝ E] {s : FamilyField E} {z : E}
    {V : Submodule ℝ E} (hs : LocalDecomposition V s z p) :
    DecomposableAt s z p :=
  .mk (V := V) (z := z) .id (by rwa [FamilyField.pull_id])

namespace RegularFamily

lemma initiallyPositive (hs : RegularFamily s) (x : X) : InitiallyPositive (s x) := (hs x).1
lemma decomposableAt (hs : RegularFamily s) (x : X) : DecomposableAt s x False := (hs x).2

variable [RegularModel X ⊤]

lemma positiveDefinite (hs : RegularFamily s) (x : X) (N : ℕ) : (s x N 1).PositiveDefinite :=
  (hs.decomposableAt x).positiveDefinite (hs.initiallyPositive x) N

lemma regular_metric [FiniteDimensional ℝ E] (hs : RegularFamily s) (N : ℕ) :
    (s.metric N).SmoothMetric ⊤ :=
  fun x => (hs.decomposableAt x).regularAt (hs.initiallyPositive x) N

end RegularFamily

end Yamabe.MetricCollapse

end

end OAI
