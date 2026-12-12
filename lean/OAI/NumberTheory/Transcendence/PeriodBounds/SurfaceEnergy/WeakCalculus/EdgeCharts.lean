module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.DirichletIntegral
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ReferenceCharts

/-!
# Across the edges

Statement package for *Arithmetic estimates* §C7 quasiconformal coordinates.

* build a conformal `Realizes` from face metrics;
* seams are transparent, even when comparing different meshes;
* in reference charts we can take conformal coordinates obtained
  by a plane homeomorphism with uniform power distortion of distance
  ratios. Uniform given bounds on reference and metric distortion;
* scalar Lipschitz in either coordinate system ⇒ Sobolev in the other
  with same Dirichlet integral for corresponding metrics.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus

open Set Filter MeasureTheory Topology SurfaceMetric MetricMesh
open scoped Manifold ContDiff

def Quasisym (C α : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ x y z, x ≠ z → dist (f x) (f y) / dist (f x) (f z) ≤
    C * max ((dist x y / dist x z) ^ α) ((dist x y / dist x z) ^ (α⁻¹))

structure Transfers (D : Set ℂ) (g : ℂ → Op) (φ : ℂ ≃ₜ ℂ) : Prop where
  conform : ∀ᵐ z ∂volume.restrict D, DifferentiableAt ℝ φ z ∧
    ∃ a : ℂ, a ≠ 0 ∧ ∀ v, fderiv ℝ φ z v = a * g z v
  scalar : ∀ ⦃s : Set ℂ⦄ ⦃u : ℂ → ℝ⦄, IsOpen s → s ⊆ D →
    (LocallyLipschitzOn s u ∨ LocallyLipschitzOn (φ '' s) (u ∘ φ.symm)) →
    Fine u s ∧ Fine (u ∘ φ.symm) (φ '' s) ∧
    AEMeasurable (den g u) (volume.restrict s) ∧
    AEMeasurable (den 1 (u ∘ φ.symm)) (volume.restrict (φ '' s)) ∧
    (∫⁻ z in s, ENNReal.ofReal (den g u z)) =
     ∫⁻ z in φ '' s, ENNReal.ofReal (den 1 (u ∘ φ.symm) z)

section

variable {S : Type} [TopologicalSpace S] {ι : Type}

def flat (e : OpenPartialHomeomorph ℂ S) (φ : ℂ ≃ₜ ℂ) : OpenPartialHomeomorph ℂ S :=
  φ.symm.toOpenPartialHomeomorph.trans e

/-- An affine germ in the interior of one face, giving `e`. -/
def Branch (p : ι → ℂ → S) (e : OpenPartialHomeomorph ℂ S) (z : ℂ)
    (i : ι) (b : ℂ) (L : Op) : Prop :=
  b ∈ interior patch ∧ ∀ᶠ w in 𝓝 z, e w = p i (b + L (w - z))

/-- `G` gives the pulled back metric (a.e.) in the piecewise affine reference chart. -/
def Pulls (g : Cloth ι) (p : ι → ℂ → S) (e : OpenPartialHomeomorph ℂ S) (G : ℂ → Op) : Prop :=
  ∀ᵐ z ∂volume.restrict e.source, 0 < (G z).det ∧
    (∃ i b L, Branch p e z i b L) ∧
    ∀ i b L, Branch p e z i b L → ∀ v, ‖G z v‖ = ‖g i b (L v)‖

/-- Metric in the chart is elliptic with distortion `K` or less a.e. -/
def Elliptic (g : Cloth ι) (p : ι → ℂ → S) (e : OpenPartialHomeomorph ℂ S) (K : ℝ) : Prop :=
  ∃ G, Pulls g p e G ∧ ∀ᵐ z ∂volume.restrict e.source, ‖G z‖ ^ 2 ≤ K * (G z).det

variable [ChartedSpace ℂ S]

structure Flattened (C α : ℝ) (g : Cloth ι) (p : ι → ℂ → S)
    (e : OpenPartialHomeomorph ℂ S) (φ : ℂ ≃ₜ ℂ) : Prop where
  tile : (flat e φ).symm ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S
  forward : Quasisym C α φ
  inverse : Quasisym C α φ.symm
  zero : φ 0 = 0
  one : φ 1 = 1
  null_iff : ∀ s ⊆ e.source, volume (φ '' s) = 0 ↔ volume s = 0
  transfer : ∃ G, Pulls g p e G ∧ Transfers e.source G φ

end

/-- Conformal coordinates across the edges (*Arithmetic estimates* §C7). -/
class EdgeCharts : Prop where
  realize {S ι : Type} [TopologicalSpace S] [T2Space S] [Finite ι]
    {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι}
    (hp : M.Presents p) (hc : M.Closed) (hg : Cloth.Smooth g) :
    ∃ _ : ChartedSpace ℂ S, IsSurface S ∧ M.Realizes g p
  seam {S ι T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [Finite ι]
    [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι}
    (hp : M.Realizes g p) (t : OpenPartialHomeomorph S T)
    (h : ∀ i, ∀ z ∈ interior patch, p i z ∈ t.source → HolAt t (p i z)) :
    ∀ x ∈ t.source, HolAt t x
  cross {S ι T κ : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [Finite ι]
    [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [Finite κ]
    {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι}
    {N : Mesh κ} {q : κ → ℂ → T} {g' : Cloth κ}
    (hp : M.Realizes g p) (hq : N.Realizes g' q) (t : OpenPartialHomeomorph S T)
    (h : ∀ i j, ∀ z ∈ interior patch, p i z ∈ t.source →
      t (p i z) ∈ q j '' (interior patch) → HolAt t (p i z)) :
    ∀ x ∈ t.source, HolAt t x
  cross_metric {S ι T κ : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [Finite ι]
    [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [Finite κ]
    {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι}
    {N : Mesh κ} {q : κ → ℂ → T} {g' : Cloth κ}
    (hp : M.Realizes g p) (hq : N.Realizes g' q) (t : OpenPartialHomeomorph S T)
    (h : ∀ i j, ∀ z ∈ interior patch, p i z ∈ t.source →
      ∀ w ∈ interior patch, t (p i z) = q j w →
        ∃ f : ℂ → ℂ, f z = w ∧ t ∘ p i =ᶠ[𝓝 z] q j ∘ f ∧ DifferentiableAt ℝ f z ∧
          0 < M.sign i * N.sign j * (fderiv ℝ f z).det ∧
          ∃ c > 0, ∀ v, ‖g' j w (fderiv ℝ f z v)‖ = c * ‖g i z v‖) :
    ∀ x ∈ t.source, HolAt t x
  matching {S ι T κ : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [Finite ι]
    [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [Finite κ]
    {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι}
    {N : Mesh κ} {q : κ → ℂ → T} {g' : Cloth κ}
    (hp : M.Realizes g p) (hq : N.Realizes g' q) (t : OpenPartialHomeomorph S T)
    (h : ∀ i, ∀ z ∈ interior patch, p i z ∈ t.source →
      ∃ j, M.neg i = N.neg j ∧ g i z = g' j z ∧ t ∘ p i =ᶠ[𝓝 z] q j) :
    ∀ x ∈ t.source, HolAt t x
  charts (K J : ℝ) (hK : 1 ≤ K) (hJ : 1 ≤ J) :
    ∃ C > 1, ∃ α ∈ Ioo (0 : ℝ) 1, ∀ {S ι : Type}
      [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [Finite ι]
      {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι} {e : OpenPartialHomeomorph ℂ S},
      M.Realizes g p → Cloth.Bounded g K → Reference M p J e →
      ∃ φ : ℂ ≃ₜ ℂ, Flattened C α g p e φ

/-- Auxiliary API for hole problems transferred from the reference side. -/
class Weight : Prop where
  light {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [Finite ι]
    {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι} (hp : M.Realizes g p)
    {u : S → ℝ} {L} (hu : FaceLip L (fun i => u ∘ p i)) : Light u
  locLip {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [Finite ι]
    {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι} (hp : M.Realizes g p)
    {u : S → ℝ} (hu : Lip u) (i : ι) : LocallyLipschitzOn (interior patch) (u ∘ p i)
  sum {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [Finite ι]
    {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι} (hp : M.Realizes g p)
    {u : S → ℝ} (hu : Light u) :
    total u = ∑' i, energy (g i) (u ∘ p i) patch
  integrable {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [Finite ι]
    {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι} (hp : M.Realizes g p)
    {u : S → ℝ} (hu : Light u) (i : ι) :
    IntegrableOn (dirichlet (g i) (u ∘ p i)) patch
  null {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [Finite ι]
    {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι} (hp : M.Realizes g p)
    (t : Tile S) : volume {z ∈ t.source | ¬ ∃ i, t z ∈ p i '' (interior patch)} = 0

/-- Ellipticity conventions (*Arithmetic estimates* §C7). -/
class Twist : Prop where
  bounded {ι : Type} [Finite ι] {g : Cloth ι} (hg : Cloth.Smooth g) :
    ∃ K ≥ (1 : ℝ), Cloth.Bounded g K
  toCharts {S ι : Type} [TopologicalSpace S] [T2Space S] [Finite ι]
    {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι} {e : OpenPartialHomeomorph ℂ S}
    (hp : M.Presents p) (hg : Cloth.Smooth g) {K J : ℝ} (hK : 1 ≤ K) (hJ : 1 ≤ J)
    (hb : Cloth.Bounded g K) (he : Reference M p J e) :
    Elliptic g p e (K * J)
  ofCover {S ι : Type} [TopologicalSpace S] [T2Space S] [Finite ι]
    {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι}
    (hp : M.Presents p) (hg : Cloth.Smooth g) {K J : ℝ} (hK : 1 ≤ K) (hJ : 1 ≤ J)
    (h : ∀ x : S, ∃ e, Reference M p J e ∧ x ∈ e.target ∧ Elliptic g p e K) :
    Cloth.Bounded g (K * J)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus
