module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.AsymmetryCriterion
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.TriangleSurface
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Asymmetry criterion via a matrix orbit

Orientation hedge for *Arithmetic estimates* §C.1.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

open scoped Matrix.Norms.Frobenius

abbrev Dyad := Matrix (Fin 2) (Fin 2) ℂ

def stretch : Dyad := Matrix.diagonal ![5/4, 4/5]

universe u

variable {X : Type u} [MetricSpace X] [WSpace X]

/-- Regular nontrivial GL₂ orbit with stabilizer containing the unitary group. -/
structure RegularOrbit (R : Dyad → X → X) (o : X) : Prop where
  acts (a : Dyad) (h : a.det ≠ 0) : Isometry (R a) ∧ WMap (R a)
  one (x : X) : R 1 x = x
  mul (a b : Dyad) (ha : a.det ≠ 0) (hb : b.det ≠ 0) (x : X) :
    R (a * b) x = R a (R b x)
  fixed (a : Dyad) (h : star a * a = 1) : R a o = o
  moves : R stretch o ≠ o
  hol (f : ℂ → Dyad) (hf : Differentiable ℂ f) (hd : ∀ z, (f z).det ≠ 0) :
    WHolo (fun z => R (f z) o) univ
  lip : LocallyLipschitzOn {a : Dyad | a.det ≠ 0} (fun a => R a o)

variable (X) [Space X]

structure OrbitAsymmetry : Prop where
  color (c : X) : OrientationSensitive c
  /-- Two valid primitives differing on a triangle. -/
  contrast : ∃ B C : Form X, B.Valid ∧ C.Valid ∧ ∃ (f : ℂ → X) (L : ℝ≥0),
    LipschitzOnWith L f MetricMesh.patch ∧ B.total f MetricMesh.patch ≠ C.total f MetricMesh.patch
  /-- Nontrivial circle orbit (for MeshCosts). -/
  chime : ∃ a : Circle →* (X ≃ᵢ X), (∀ t, WMap (a t)) ∧ ∃ x,
    Continuous (fun t => a t x) ∧ ∃ s t, a s x ≠ a t x

class Diamond : Prop where
  gleaming
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {R : Dyad → X → X} {o : X} (p : RegularOrbit R o) :
    OrbitAsymmetry X

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
