module
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
public import OAI.Analysis.Harmonic.CircleMeasure

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Filter
open scoped unitInterval Topology NNReal

open Metric MeasureTheory

class WSpace (X : Type*) [MetricSpace X] where
  wCenter : C(Circle, X) → X
  wCenter_const (x : X) : wCenter (ContinuousMap.const _ x) = x
  dist_wCenter_le (u v : C(Circle, X)) :
    dist (wCenter u) (wCenter v) ≤ ∫ z, dist (u z) (v z) ∂circleMeasure

export WSpace (wCenter wCenter_const dist_wCenter_le)
attribute [simp] WSpace.wCenter_const

variable {X Y Z : Type*}
  [MetricSpace X] [WSpace X] [MetricSpace Y] [WSpace Y] [MetricSpace Z] [WSpace Z]

/-- Map respecting centers. -/
structure WMap (f : X → Y) : Prop where
  continuous : Continuous f
  map (u : C(Circle, X)) (v : C(Circle, Y)) (h : ∀ z, f (u z) = v z) :
    f (wCenter u) = wCenter v

theorem WMap.comp {g : Y → Z} {f : X → Y} (hg : WMap g) (hf : WMap f) :
    WMap (g ∘ f) where
  continuous := hg.continuous.comp hf.continuous
  map u v h := by
    let w : C(Circle, Y) := ⟨_, hf.continuous.comp u.continuous⟩
    rw [Function.comp_apply, hf.map u w (fun _ => rfl)]
    exact hg.map w v h

/-- Bivariate version respecting paired interpolation. -/
structure WMap₂ (f : X → Y → Z) : Prop where
  continuous : Continuous (Function.uncurry f)
  map (u : C(Circle, X)) (v : C(Circle, Y)) (w : C(Circle, Z))
    (h : ∀ z, f (u z) (v z) = w z) : f (wCenter u) (wCenter v) = wCenter w

/-- Subspace preserved by centers. -/
def WClosed (s : Set X) : Prop :=
  ∀ u : C(Circle, X), (∀ z, u z ∈ s) → wCenter u ∈ s

@[implicit_reducible] def WClosed.space {s : Set X} (h : WClosed s) : WSpace s where
  wCenter u :=
    let v : C(Circle, X) := ⟨_, continuous_subtype_val.comp u.continuous⟩
    ⟨wCenter v, h _ (fun z => (u z).property)⟩
  wCenter_const x := Subtype.ext (wCenter_const (x : X))
  dist_wCenter_le _ _ := dist_wCenter_le _ _

theorem WClosed.wMap_val {s : Set X} (h : WClosed s) :
    letI := h.space
    WMap (fun x : s => (x : X)) := by
  let := h.space
  refine ⟨continuous_subtype_val, fun u v huv => ?_⟩
  let w : C(Circle, X) := ⟨_, continuous_subtype_val.comp u.continuous⟩
  exact show wCenter w = wCenter v from congrArg _ (ContinuousMap.ext huv)

theorem wCenter_dist_le (u : C(Circle, X)) (x : X) :
    dist (wCenter u) x ≤ ∫ z, dist (u z) x ∂circleMeasure := by
  simpa using dist_wCenter_le u (ContinuousMap.const _ x)

theorem loop_integrable {f : Circle → ℝ} (hf : Continuous f) :
    Integrable f circleMeasure := by
  simpa using hf.continuousOn.integrableOn_compact (μ := circleMeasure)
    (isCompact_univ (X := Circle))

theorem lipschitz_wCenter : LipschitzWith 1 (wCenter (X := X)) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  refine (dist_wCenter_le u v).trans ?_
  calc
    _ ≤ ∫ _z : Circle, dist u v ∂circleMeasure :=
      integral_mono (loop_integrable (u.continuous.dist v.continuous))
        (integrable_const _) (fun z => ContinuousMap.dist_apply_le_dist z)
    _ = _ := by simp

@[fun_prop] theorem continuous_wCenter : Continuous (wCenter (X := X)) :=
  lipschitz_wCenter.continuous

/-- W-holomorphic disk laws, tested on all analytic disks landing in the set.
No open-set requirement. -/
structure WHolo (f : ℂ → X) (s : Set ℂ) : Prop where
  continuousOn : ContinuousOn f s
  center (φ : ℂ → ℂ)
    (hφ : ContinuousOn φ (closedBall 0 1) ∧ DifferentiableOn ℂ φ (ball 0 1))
    (hs : Set.MapsTo φ (closedBall 0 1) s)
    (u : C(Circle, X)) (hu : ∀ z : Circle, u z = f (φ z)) : wCenter u = f (φ 0)

/-- Disk extension principle. -/
class DiskSpace (X : Type*) [MetricSpace X] [WSpace X] : Prop where
  extend (u : C(Circle, X)) :
    ∃ f : ℂ → X, WHolo f (closedBall 0 1) ∧ ∀ z : Circle, f z = u z
