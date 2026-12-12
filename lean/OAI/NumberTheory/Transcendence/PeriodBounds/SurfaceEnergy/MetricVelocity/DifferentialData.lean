module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DirichletDensity
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Metric differentiation: specification

*Arithmetic estimates* §C.7, paragraph "The metric differential."
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity

open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
open OAI.NumberTheory.Transcendence.Schanuel.CAT

/-- Smooth positive definite metric on a region in plane coordinates. -/
structure Tensor (G : ℂ → Op) (s : Set ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ G s
  pos : ∀ z ∈ s, (G z).IsSymmetric ∧ ∀ v : ℂ, v ≠ 0 → 0 < quad (G z) v

/-- Smooth positive coframe, encoding a metric as gᵀg. -/
structure Frame (g : ℂ → Op) (s : Set ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ g s
  pos : ∀ z ∈ s, 0 < (g z).det

/-- Metric differentiation. -/
structure Foundations.{u, v} : Prop where
  locallyUniform {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {X : Type v} [MetricSpace X]
      {f : E → X} {s : E → ℝ} {x : E} (h : HasMDAt f s x)
      {K : Set (E × E)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun r : ℝ => fun p : E × E => dist (f (x + r • p.1)) (f (x + r • p.2)) / r)
      (fun p => s (p.1 - p.2)) (𝓝[>] (0 : ℝ)) K
  ae {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E]
      {X : Type v} [MetricSpace X]
      {f : E → X} {s : Set E} (hs : IsOpen s) (hf : LocallyLipschitzOn s f) :
    ∀ᵐ x ∂volume.restrict s, ∃ p : Seminorm ℝ E, HasMDAt f p x
  germ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {X : Type v} [MetricSpace X] {f f' : E → X} {s : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] f') :
    HasMDAt f s x ↔ HasMDAt f' s x
  unique_speed {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {X : Type v} [MetricSpace X]
      {f : E → X} {s : E → ℝ} {x : E} (h : HasMDAt f s x) (v : E) {l : ℝ} :
    Tendsto (fun r : ℝ => dist (f (x + r • v)) (f x) / r) (𝓝[>] (0 : ℝ)) (𝓝 l) ↔
      l = s v
  quadrilateral {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {X : Type v} [MetricSpace X] [Space X]
      {f : E → X} {p : E → ℝ} {x : E} (h : HasMDAt f p x) :
    (∀ a b c d : E, p (a - c) ^ 2 + p (b - d) ^ 2 ≤
      p (a - b) ^ 2 + p (b - c) ^ 2 + p (c - d) ^ 2 + p (d - a) ^ 2) ∧
      ∀ a b : E, p (a + b) ^ 2 + p (a - b) ^ 2 = 2 * (p a ^ 2 + p b ^ 2)
  quadratic {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {X : Type v} [MetricSpace X] [Space X]
      {f : E → X} {p : E → ℝ} {x : E} (h : HasMDAt f p x) :
    ∃ q : QuadraticForm ℝ E, ∀ v, p v ^ 2 = q v

  coframe (G : ℂ → Op) (s : Set ℂ) :
    Tensor G s ↔ ∃ g : ℂ → Op, Frame g s ∧ ∀ z ∈ s, G z = (g z).adjoint * g z
  gram (g : Op) (v : ℂ) :
    quad (g.adjoint * g) v = ‖g v‖ ^ 2
  inverse {g : Op} (h : 0 < g.det) :
    g.inverse * g = 1 ∧ g * g.inverse = 1
  distortion {g : Op} (h : 0 < g.det) :
    ‖g‖ ^ 2 / g.det = ‖g‖ * ‖g.inverse‖
  ellipticity {g : Op} (h : 0 < g.det) {K : ℝ} (hK : 0 ≤ K) :
    ‖g‖ ^ 2 ≤ K * g.det ↔
      ∃ c : ℝ, 0 < c ∧ ∀ v : ℂ, c * ‖v‖ ≤ ‖g v‖ ∧ ‖g v‖ ≤ K * c * ‖v‖
  almost_everywhere {X : Type v} [MetricSpace X] [Space X]
      {s : Set ℂ} (hs : s =ᵐ[volume] interior s) {f : ℂ → X} (hf : LocallyLipschitzOn s f) :
    ∀ᵐ z ∂volume.restrict s,
      (qField f z).IsPositive ∧ HasQAt f (quad (qField f z)) z
  unique {X : Type v} [MetricSpace X] {f : ℂ → X} {z : ℂ}
      {q : Op} (hq : q.IsPositive) (h : HasQAt f (quad q) z) :
    qField f z = q
  formula {X : Type v} [MetricSpace X] {f : ℂ → X} {z : ℂ} {g : ℂ → Op}
      (h : 0 < (g z).det) :
    let G := (g z).adjoint * g z
    let T := G.inverse * qField f z
    G.det = (g z).det ^ 2 ∧
    dirichlet g f z = LinearMap.trace ℝ ℂ T.toLinearMap / 2 * √G.det ∧
      mapJac f z = √T.det * √G.det ∧ 0 ≤ T.det
  comparison {X : Type v} [MetricSpace X] {f : ℂ → X} {z : ℂ} {g : ℂ → Op}
      (h : 0 < (g z).det) :
    0 ≤ mapJac f z ∧ mapJac f z ≤ dirichlet g f z
  real {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) {g : ℂ → Op} (h : 0 < (g z).det) :
    dirichlet g f z = ‖(fderiv ℝ f z).comp (g z).inverse‖ ^ 2 / 2 * (g z).det
  standard (s : Set ℂ) : Frame 1 s
  real_space : Space ℝ
  standard_real {f : ℂ → ℝ} {s : Set ℂ}
      (hs : s =ᵐ[volume] interior s) (hf : LocallyLipschitzOn s f) :
    ∀ᵐ z ∂volume.restrict s,
      DifferentiableAt ℝ f z ∧ dirichlet 1 f z = ‖fderiv ℝ f z‖ ^ 2 / 2
  local_density {X : Type v} [MetricSpace X] {Y : Type u} [MetricSpace Y]
      {f : ℂ → X} {f' : ℂ → Y} {z : ℂ} {g : ℂ → Op} {r : ℝ} (hr : 0 ≤ r)
      (h : ∀ᶠ p in 𝓝 (z,z), dist (f p.1) (f p.2) = r * dist (f' p.1) (f' p.2)) :
    dirichlet g f z = r ^ 2 * dirichlet g f' z ∧ mapJac f z = r ^ 2 * mapJac f' z
  natural {X : Type v} [MetricSpace X] {f : ℂ → X} {z : ℂ} {g g' : ℂ → Op}
      (hg : 0 < (g z).det) {e : ℂ → ℂ} (he : ContDiffAt ℝ 1 e z) {a : ℝ} (ha : 0 < a)
      (h : ∀ v, ‖g' (e z) (fderiv ℝ e z v)‖ = a * ‖g z v‖) :
    dirichlet g (f ∘ e) z = dirichlet g' f (e z) * |(fderiv ℝ e z).det| ∧
      mapJac (f ∘ e) z = mapJac f (e z) * |(fderiv ℝ e z).det|
  integrable {X : Type v} [MetricSpace X] [Space X]
      {s : Set ℂ} (hs : IsCompact s) (hs' : s =ᵐ[volume] interior s)
      {g : ℂ → Op} (hg : Frame g s)
      {f : ℂ → X} {K : ℝ≥0} (hf : LipschitzOnWith K f s) :
    IntegrableOn (dirichlet g f) s ∧ IntegrableOn (mapJac f) s
  integrable_compact {X : Type v} [MetricSpace X] [Space X]
      {s k : Set ℂ} (hs : IsOpen s) (hk : IsCompact k) (hks : k ⊆ s)
      {g : ℂ → Op} (hg : Frame g s)
      {f : ℂ → X} (hf : LocallyLipschitzOn s f) :
    IntegrableOn (dirichlet g f) k ∧ IntegrableOn (mapJac f) k
  extension {X : Type v} [MetricSpace X] {Y : Type u} [MetricSpace Y]
      {f : ℂ → X} {f' : ℂ → Y} {g : ℂ → Op} {s : Set ℂ} (hs : s =ᵐ[volume] interior s)
      (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) = dist (f' x) (f' y)) :
    energy g f s = energy g f' s ∧ mapArea f s = mapArea f' s

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity
