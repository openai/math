module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Surfaces
public import Mathlib.Topology.Algebra.Module.Determinant


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set SurfaceMetric
open scoped ContDiff NNReal

/-- Standard closed right triangle. -/
def patch : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

def corner : Fin 3 → ℂ
  | 0 => 0
  | 1 => 1
  | 2 => Complex.I

/-- The `j`-th edge goes from corner `j` to corner `j+1`. -/
def edge (j : Fin 3) (t : ℝ) : ℂ :=
  (1 - t) • corner j + t • corner (j + 1)

abbrev Edge (ι : Type) := ι × Fin 3

structure Mesh (ι : Type) where
  neg : ι → Bool
  twin : Edge ι → Edge ι
  rim : Set (Edge ι)
  invol : Function.Involutive twin
  fixed : ∀ ⦃e⦄, e ∈ rim → twin e = e

variable {ι : Type}

/-- Facewise Lipschitz, with constant `L`. -/
def FaceLip {X : Type*} [PseudoEMetricSpace X] (L : ℝ≥0) (f : ι → ℂ → X) : Prop :=
  ∀ i, LipschitzOnWith L (f i) patch

namespace Mesh

variable (M : Mesh ι)

/-- No boundary edges. -/
def Closed : Prop := M.rim = ∅

/-- The same mesh with reversed orientation. -/
def rev : Mesh ι := { M with neg := fun i => !(M.neg i) }

def sign (i : ι) : ℝ := if M.neg i then -1 else 1

/-- Oriented edge. -/
def side (e : Edge ι) (t : ℝ) : ℂ := edge e.2 (if M.neg e.1 then 1 - t else t)

/-- Facewise data agree on paired edges. -/
def Fits {X : Type*} (f : ι → ℂ → X) : Prop :=
  ∀ ⦃e⦄, e ∉ M.rim → ∀ t ∈ Icc (0:ℝ) 1,
    f e.1 (M.side e t) = f (M.twin e).1 (M.side (M.twin e) (1 - t))

inductive Stitch : ι × ℂ → ι × ℂ → Prop
  | side {e} (he : e ∉ M.rim) {t} (ht : t ∈ Icc (0:ℝ) 1) :
      Stitch (e.1, M.side e t) ((M.twin e).1, M.side (M.twin e) (1 - t))

def Rel (a b : ι × ℂ) : Prop := Relation.EqvGen M.Stitch a b

/-- Every vertex valence is at most `n`: count *corners* glued together. -/
def Bounded (n : ℕ) : Prop :=
  ∀ a, Set.ncard {e : Edge ι | M.Rel a (e.1, corner e.2)} ≤ n

structure Presents {S : Type*} [TopologicalSpace S] (p : ι → ℂ → S) : Prop where
  continuous (i : ι) : ContinuousOn (p i) patch
  fits : M.Fits p
  surj (x : S) : ∃ i z, z ∈ patch ∧ p i z = x
  inj : ∀ ⦃i z j w⦄, z ∈ patch → w ∈ patch → p i z = p j w → M.Rel (i,z) (j,w)

end Mesh

/-- Facewise metric, specified as a positive co-frame; conditions in `Smooth`. -/
abbrev Cloth (ι : Type) := ι → ℂ → (ℂ →L[ℝ] ℂ)

namespace Cloth

structure Smooth (g : Cloth ι) : Prop where
  contDiff (i) : ContDiffOn ℝ ∞ (g i) patch
  pos (i) : ∀ z ∈ patch, 0 < (g i z).det

def Bounded (g : Cloth ι) (K : ℝ) : Prop :=
  ∀ i, ∀ z ∈ patch, ‖g i z‖ ^ 2 ≤ K * (g i z).det

end Cloth

namespace Mesh

/-- A conformal presentation. Requires conformity to the face metrics and
orientation on the open faces; no separate condition on the seams. -/
structure Realizes (M : Mesh ι) (g : Cloth ι) {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    (p : ι → ℂ → S) : Prop extends M.Presents p where
  closed : M.Closed
  smooth : Cloth.Smooth g
  conform (i) (c : Tile S) : ∀ z ∈ interior patch, p i z ∈ c.target →
    ContDiffAt ℝ ∞ (c.symm ∘ p i) z ∧ ∃ a : ℂ, a ≠ 0 ∧
      ∀ v, fderiv ℝ (c.symm ∘ p i) z v =
        a * (if M.neg i then star (g i z v) else g i z v)

end Mesh

variable {S : Type*}

/-- Can be linked by a chain of face steps of given total length. -/
inductive Trail (p : ι → ℂ → S) : S → S → ℝ → Prop
  | refl (x) : Trail p x x 0
  | step (i) {z w} : z ∈ patch → w ∈ patch → Trail p (p i z) (p i w) (dist z w)
  | trans {x y z r s} : Trail p x y r → Trail p y z s → Trail p x z (r + s)

/-- Truncated metric from right-triangle coordinates (use `r > 0`). -/
def tread (p : ι → ℂ → S) (r : ℝ) (x y : S) : ℝ :=
  sInf (insert r {s | Trail p x y s})

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh
