module
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Gauge.MonopoleMap
public import OAI.Yamabe.Monopole.Linearization
public import OAI.Yamabe.Gauge.ConfigurationAction
public import OAI.Yamabe.Monopole.FamilyDef
public import OAI.Yamabe.Manifolds.InfinitesimalAction
import OAI.Yamabe.Gauge.SobolevConvergence

namespace OAI

/-!
Smoothing for Sobolev monopoles modulo gauge on a compact four-manifold.
Manifolds, bundles, equations are smooth. No topological or index requirements.
Proof: apply submersion theorem (adding smooth columns) to gauge row along the orbit.
Then bootstrap by augmented ellipticity.
-/

public section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances
namespace Yamabe.Gauge

open Regularity
open Manifolds Sobolev Monopole Filter Topology

sobModels X E
variable [CompactSpace X] [Boundaryless X]
  {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)] {m : ℕ} [HighOrder m]
  {q : Equation X}

/-- A weak solution (high Sobolev) becomes smooth after arbitrarily small gauge.
More generally the rhs may be nonzero and smoother in every gauge,
e.g. solutions of a lower-order perturbed equation. -/
theorem smooth_of_relift (hq : q.RegularBackground B.rotationBundle) (x : ConfigurationSpace B (m+1))
    (hlift : ∀ (n : ℕ), m ≤ n → ∀ (g : SobolevGaugeGroup B (m+2)),
      let c := configuration ((configurationAction B (m+1)).act g x)
      SobolevConfig B (n+1) c → B.equationTarget.SobolevSection (n+1) (q.operator B c)) :
    ∃ᶠ g : SobolevGaugeGroup B (m+2) in 𝓝 1, B.SmoothConfig ⊤ (configuration ((configurationAction B (m+1)).act g x)) := by
  have hA := ref_smooth B
  refine (orbit_hit _ _ (dense_rows B m) x _
    (fredholm_row_velocity (solder hq) hA x)).mono ?_
  intro g hr
  exact closed_boot hq hA _ hr (fun n hn => hlift n hn g)

theorem smooth_of_zero (hq : q.RegularBackground B.rotationBundle) {x : ConfigurationSpace B (m+1)}
    (hx : monopoleMap B q m x = 0) :
    ∃ᶠ g : SobolevGaugeGroup B (m+2) in 𝓝 1, B.SmoothConfig ⊤ (configuration ((configurationAction B (m+1)).act g x)) := by
  have hA := ref_smooth B
  refine (orbit_hit _ _ (dense_rows B m) x _
    (fredholm_row_velocity (solder hq) hA x)).mono ?_
  intro g hr p
  exact exact_boot hq hA (zero_act hq hx g) hr p (Boundaryless.inside p)

/-- Exactness over smooth sections implies exactness in the middle of the Sobolev
tangent complex. -/
theorem ker_le_of_smoothExact (hq : q.RegularBackground B.rotationBundle)
    {x : ConfigurationSpace B (m+1)}
    (hs : B.SmoothConfig ⊤ (configuration x)) (hx : monopoleMap B q m x = 0)
    (he : ∀ dz : Configuration X, B.configDifferences.SmoothSection ⊤ dz → q.linearization B (configuration x) dz = 0 →
      ∃ ξ, B.gaugeAlgebraBundle.SmoothSection ⊤ ξ ∧ B.actionDerivative ξ (configuration x) = dz) :
    (fderiv ℝ (monopoleMap B q m) x).ker ≤ ((configurationAction B (m+1)).velocity x).range := by
  have hA := ref_smooth B
  refine orbit_exact _ _ (dense_rows B m) x _ _
    (fredholm_row_velocity (solder hq) hA x)
    ((contDiff_Q B m hq).differentiable (by simp) x)
    (zero_act hq hx) ?_
  intro y hr hy
  have hlin : q.linearization B (configuration x) y.val = 0 := by
    rw [← fderiv_Q_val B m hq, hy]
    rfl
  obtain ⟨ξ,hξ,hact⟩ := he _ (lin_boot hq hA hs y hr hlin) hlin
  have hB : B.Regular ⊤ := Fact.out
  refine ⟨(⟨ξ,hξ.sob hB.gaugeAlgebraBundle⟩ : B.gaugeAlgebraBundle.SobolevSections (m+2)), HilbertSections.val_injective ?_⟩
  exact (configurationAction_velocity x _).trans hact

/-- Upgrade convergence to every Sobolev order via small gauges. -/
theorem converge_smooth
    {P : Type} [TopologicalSpace P] [Space P] {f : P → Equation X}
    (hf : Equation.RegularFamily B.rotationBundle f)
    {ι : Type} {l : Filter ι} {p : ι → P} {p₀ : P} (hp : Tendsto p l (𝓝 p₀))
    {x : ι → ConfigurationSpace B (m+1)} {x₀ : ConfigurationSpace B (m+1)}
    (hs : B.SmoothConfig ⊤ (configuration x₀)) (hx₀ : monopoleMap B (f p₀) m x₀ = 0)
    (hx : ∀ᶠ i in l, monopoleMap B (f (p i)) m (x i) = 0)
    (ht : Tendsto x l (𝓝 x₀)) :
    ∃ g : ι → SobolevGaugeGroup B (m+2), Tendsto g l (𝓝 1) ∧
      (∀ᶠ i in l, B.SmoothConfig ⊤ (configuration ((configurationAction B (m+1)).act (g i) (x i)))) ∧
      ∀ n ≥ m, Tendsto (fun i =>
        toConfigurationSpace B (n+1) (configuration ((configurationAction B (m+1)).act (g i) (x i))))
        l (𝓝 (toConfigurationSpace B (n+1) (configuration x₀))) := by
  have hB : B.Regular ⊤ := Fact.out
  have hA := ref_smooth B
  obtain ⟨K, g, hK, fd, hg, hmem⟩ :=
    orbit_columns _ _ (dense_rows B m) ht
      (((smooth_Row hB (solder_fam hf) (cfam_const hA)).continuous.tendsto _).comp hp)
      (fredholm_row_velocity (solder (hf.apply p₀ hB.rotationBundle)) hA x₀)
  refine ⟨g, hg, upgrade hf hA hp hs hx₀ ?_ ?_ hK fd hmem⟩
  · filter_upwards [hx] with i hi
    exact zero_act (hf.apply _ hB.rotationBundle) hi _
  · simpa using! ((configurationAction B (m+1)).continuous_act.tendsto _).comp (hg.prodMk_nhds ht)

end Yamabe.Gauge

end
end OAI
