module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.TriangleSurface

/-!
# Triangle edge isotopies

*Arithmetic estimates* L7204, primitive.

Given interval diffeomorphisms on the three edges, extend their linear
isotopies. Include integrating smooth time-dependent fields extending the
velocity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

local notation "I" => Icc (0:ℝ) 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Motion (A : Set E) where
  run : ℝ → E → E
  rev : ℝ → E → E
  velocity : ℝ → E → E
  smooth {t x} : t ∈ I → x ∈ A → ContDiffAt ℝ ∞ (Function.uncurry run) (t,x)
  rev_smooth {t x} : t ∈ I → x ∈ A → ContDiffAt ℝ ∞ (Function.uncurry rev) (t,x)
  velocity_smooth {t x} : t ∈ I → x ∈ A → ContDiffAt ℝ ∞ (Function.uncurry velocity) (t,x)
  start : EqOn (run 0) id A
  bij {t} : t ∈ I → BijOn (run t) A A
  rev_bij {t} : t ∈ I → BijOn (rev t) A A
  inverses {t} : t ∈ I → InvOn (rev t) (run t) A A
  derivative {t x} : t ∈ I → x ∈ A →
    HasDerivAt (run · x) (velocity t (run t x)) t

structure SweepEdges (H : Fin 3 → ℝ → ℝ) where
  line : Fin 3 → Motion I
  interp (j) {t x} : t ∈ I → x ∈ I → (line j).run t x = (1-t)*x + t*H j x
  speed (j) {t x} : t ∈ I → x ∈ I → (line j).velocity t x =
    H j ((line j).rev t x) - (line j).rev t x
  still (j) {t} : t ∈ I → (line j).velocity t 0 = 0 ∧ (line j).velocity t 1 = 0
  tri : Motion patch
  flow (j) {t x} : t ∈ I → x ∈ I →
    tri.run t (edge j x) = edge j ((line j).run t x)
  finish (j) {x} : x ∈ I → tri.run 1 (edge j x) = edge j (H j x)
  field (j) {t x} : t ∈ I → x ∈ I →
    tri.velocity t (edge j x) = (line j).velocity t x • (corner (j+1) - corner j)
  signed {t z} : t ∈ I → z ∈ patch → 0 < (fderiv ℝ (tri.run t) z).det

class Kinetic : Prop where
  extend (H : Fin 3 → ℝ → ℝ)
    (smooth : ∀ j, ContDiffOn ℝ ∞ (H j) I)
    (ends : ∀ j, H j 0 = 0 ∧ H j 1 = 1)
    (pos : ∀ j, ∀ x ∈ I, 0 < derivWithin (H j) I x) :
    Nonempty (SweepEdges H)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
