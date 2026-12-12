module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.TriangleSurface

/-!
# Comparing dissections

Interface, *Arithmetic estimates* §C7 and following.

Two levels:
* `Diff`: an a.e. smooth identification between two families of triangles.
* `Dissection`: cutting up a given space into triangles regular with
  respect to shared coordinates. (These coordinates only get tested
  after pulling back to triangles.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter MeasureTheory Set MetricMesh Topology
open scoped ContDiff

/-- Sign convention matching Mesh. -/
def sgn (neg : Bool) : ℝ := if neg then -1 else 1

/-- A patch-a.e. partition indexed by `ι`. -/
structure Divides {ι : Type} (U : ι → Set ℂ) : Prop where
  sub (i) : U i ⊆ interior patch
  disjoint : Pairwise (Function.onFun Disjoint U)
  cover : ∀ᵐ z ∂volume.restrict patch, ∃ i, z ∈ U i

/-- Smooth transitions modulo null sets. -/
structure Diff (ι κ : Type) where
  e : ι → κ → OpenPartialHomeomorph ℂ ℂ
  source (i) : Divides (fun j => (e i j).source)
  target (j) : Divides (fun i => (e i j).target)
  smooth (i j) : ContDiffOn ℝ ∞ (e i j) (e i j).source
  regular (i j) : ∀ z ∈ (e i j).source, (fderiv ℝ (e i j) z).det ≠ 0

variable {ι κ S : Type}

namespace Diff
variable (D : Diff ι κ)

def Oriented (n : ι → Bool) (m : κ → Bool) : Prop :=
  ∀ i j z, z ∈ (D.e i j).source →
    0 < sgn (n i) * sgn (m j) * (fderiv ℝ (D.e i j) z).det

def Matches {X : Type*} (p : ι → ℂ → X) (q : κ → ℂ → X) : Prop :=
  ∀ i j, EqOn (p i) (q j ∘ D.e i j) (D.e i j).source

/-- Compatibility of real (possibly signed) densities. -/
def Compat (f : ι → ℂ → ℝ) (g : κ → ℂ → ℝ) : Prop :=
  ∀ i j, ∀ᵐ z ∂volume.restrict (D.e i j).source,
    f i z = |(fderiv ℝ (D.e i j) z).det| * g j (D.e i j z)
end Diff

variable [TopologicalSpace S]

/-- A regular triangular plot. `g x` are coordinates at `x`.
Use e.g. when `g x` are smooth oriented coordinates, or their composition
with the projection from a surface with cuts. -/
structure Plot (g : S → S → ℂ) (neg : Bool) (q : ℂ → S) : Prop where
  continuous : ContinuousOn q patch
  interior : IsOpenEmbedding ((interior patch).domRestrict q)
  model : ∀ z ∈ patch, ∃ f : ℂ → ℂ,
    g (q z) ∘ q =ᶠ[𝓝[patch] z] f ∧ ContDiffAt ℝ ∞ f z ∧
      0 < sgn neg * (fderiv ℝ f z).det

/-- Covering by regular plots with disjoint interiors. -/
structure Dissection (g : S → S → ℂ) (n : ι → Bool) (p : ι → ℂ → S) : Prop where
  plot (i) : Plot g (n i) (p i)
  disjoint : Pairwise (Function.onFun Disjoint fun i => p i '' interior patch)
  cover (x : S) : ∃ i z, z ∈ patch ∧ p i z = x

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
