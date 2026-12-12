module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.Barycenter
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# Vocabulary, real centers and rescaling

Further conventions for §C of *Arithmetic estimates*.
We use `OAI.Analysis.Harmonic.Subharmonic` (continuous subharmonic functions).

On the real line we use centers given by the usual integral average.
See `Planet.Bary` for the metric (CAT) structure.

Rescaling: adapt/port from the alphabet-indexed rescaling in
`OAI.NumberTheory.Transcendence.Schanuel.D.Ancient.Model`, also `Wide` from
`OAI.NumberTheory.Transcendence.IteratedPeriods.Twirl.Final`, to work on arbitrary individual
spaces with a chosen scale factor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

section
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}

/-- Use on open sets. -/
def SH (f : S → ℝ) (U : Set S) : Prop :=
  ∀ t : Tile S, OAI.Analysis.Harmonic.Subharmonic (f ∘ t) (t.source ∩ t ⁻¹' U)

/-- Components with data. -/
def bay (P : ι → Port S) : Set S :=
  {x | ∃ i, (P i).center ∈ connectedComponent x}

def Port.core (p : Port S) : Set S :=
  p.tile '' ball 0 p.radius

/-- Closed ocean (includes boundaries). -/
def sea (P : ι → Port S) : Set S :=
  (⋃ i, (P i).core)ᶜ

/-- Logarithmic margin at one hole.
The open enlarged disk should avoid the other holes. -/
structure Width (P : ι → Port S) (i : ι) (w : ℝ) : Prop where
  pos : 0 < w
  sound : ((P i).add w).sound
  clear (j : ι) (hne : j ≠ i) : Disjoint ((P i).add w).core (P j).disk

def widen (P : ι → Port S) (r : ι → ℝ) : ι → Port S := fun i => (P i).add (r i)

end

instance : WSpace ℝ where
  wCenter u := ∫ z, u z ∂OAI.Analysis.Harmonic.circleMeasure
  wCenter_const x := by simp
  dist_wCenter_le u v := by
    rw [dist_eq_norm, ← integral_sub (loop_integrable u.continuous) (loop_integrable v.continuous)]
    simp_rw [dist_eq_norm]
    exact norm_integral_le_integral_norm _

theorem real_wCenter (u : C(Circle, ℝ)) :
    wCenter u = ∫ z, u z ∂OAI.Analysis.Harmonic.circleMeasure := rfl

section
variable {ι : Type*} {X : Type*} [MetricSpace X] [Space X]

/-- Use as clamped chord on tuples. -/
def slide (a b : ι → X) (t : ℝ) : ι → X := fun i => chord (a i) (b i) (step t)

end

/-! ### Changing units -/

@[ext] structure Zoom (s : ℝ) (X : Type*) where
  val : X

namespace Zoom

variable {s : ℝ} {X : Type*}

instance [Nonempty X] : Nonempty (Zoom s X) := Nonempty.map mk inferInstance

variable [Fact (0 < s)] [MetricSpace X]

instance : MetricSpace (Zoom s X) where
  dist x y := s * dist x.val y.val
  dist_self _ := by simp
  dist_comm _ _ := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle ..) (Fact.out (p := 0 < s)).le
  eq_of_dist_eq_zero h :=
    Zoom.ext (dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
      (Fact.out (p := 0 < s)).ne'))

theorem dist_def (a b : Zoom s X) : dist a b = s * dist a.val b.val := rfl

def smaller : Zoom s X ≃ᵤ X where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  uniformContinuous_toFun := by
    have hs : 0 < s := Fact.out
    refine LipschitzWith.uniformContinuous (K := ⟨s⁻¹, by positivity⟩)
      (LipschitzWith.of_dist_le_mul fun a b => ?_)
    change dist a.val b.val ≤ s⁻¹ * (s * dist a.val b.val)
    rw [inv_mul_cancel_left₀ hs.ne']
  uniformContinuous_invFun :=
    LipschitzWith.uniformContinuous (K := ⟨s, (Fact.out (p := 0 < s)).le⟩)
      (LipschitzWith.of_dist_le_mul fun _ _ => le_rfl)

@[fun_prop] theorem continuous_val : Continuous (val : Zoom s X → X) :=
  smaller.continuous

@[fun_prop] theorem continuous_mk : Continuous (mk : X → Zoom s X) :=
  smaller.symm.continuous

instance [CompleteSpace X] : CompleteSpace (Zoom s X) :=
  smaller.completeSpace_iff.mpr inferInstance

instance [Space X] : Space (Zoom s X) where
  segment a b t := by
    refine ⟨mk (chord a.val b.val t), fun z => ?_⟩
    simp only [dist_def]
    linear_combination s ^ 2 * cn a.val b.val t z.val

def toLoop (u : C(Circle, Zoom s X)) : C(Circle, X) :=
  ⟨fun z => (u z).val, continuous_val.comp u.continuous⟩

variable [WSpace X]

instance : WSpace (Zoom s X) where
  wCenter u := mk (wCenter (toLoop u))
  wCenter_const x := Zoom.ext (wCenter_const x.val)
  dist_wCenter_le u v := by
    simp only [dist_def, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (dist_wCenter_le (toLoop u) (toLoop v))
      (Fact.out (p := 0 < s)).le

theorem wMap_val : WMap (val : Zoom s X → X) where
  continuous := continuous_val
  map u v h := congrArg wCenter (show toLoop u = v from ContinuousMap.ext h)

theorem wMap_mk : WMap (mk : X → Zoom s X) where
  continuous := continuous_mk
  map u v h := Zoom.ext (congrArg wCenter (show u = toLoop v from
    ContinuousMap.ext fun z => congrArg val (h z)))

instance [DiskSpace X] : DiskSpace (Zoom s X) :=
  wMap_val.disk smaller.injective

end Zoom

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
