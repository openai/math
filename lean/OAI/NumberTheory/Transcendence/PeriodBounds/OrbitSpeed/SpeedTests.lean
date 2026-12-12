module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Variants on testing orbit speed

Companion to `Meter`. Including bounds specific to one generator.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open Filter NormedSpace OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Topology ENNReal Matrix.Norms.Frobenius

variable [Digit] {A : Arena} {t : Therm}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => ComplexState A t ι
local notation "F" => Matrix ι ι ℂ

def streak (x : X) (v : F) : ℝ≥0∞ :=
  ⨆ s : ℝ, ENNReal.ofReal (dist (x.wire (exp (s • v))) x / |s|)

structure LinesAt : Prop where
  velocity (x : X) (v : F) : Tendsto
    (fun s : ℝ => ENNReal.ofReal (dist (x.wire (exp (s • v))) x / |s|))
    (𝓝[≠] 0) (𝓝 (streak x v))
  closed (v : F) (c : ℝ≥0∞) : IsClosed {x : X | streak x v ≤ c}
  convex (x y : X) (v : F) (r : unitInterval) :
    streak (chord x y r) v ≤ ENNReal.ofReal (1 - (r : ℝ)) * streak x v +
      ENNReal.ofReal r * streak y v
  preserve (x y : X) (v : F) (c : ℝ≥0∞) (hx : streak x v ≤ c) (hy : streak y v ≤ c)
      (r : unitInterval) : streak (chord x y r) v ≤ c
  orbit (x : X) (B : ℝ) : OrbitBound x B ↔ Infinitesimal general x B
  exp (x : X) (B : ℝ) : OrbitBound x B ↔
    0 ≤ B ∧ ∀ v, streak x v ≤ ENNReal.ofReal (B * ‖v‖)

end

structure TracksAt : Prop where
  lines (ι : Type) [Fintype ι] [DecidableEq ι] : LinesAt (A := A) (t := t) (ι := ι)
  su (x : ComplexState A t Bool) (B : ℝ) : SUCap x B ↔ Infinitesimal special x B
  su_exp (x : ComplexState A t Bool) (B : ℝ) : SUCap x B ↔
    0 ≤ B ∧ ∀ v : Two, (∀ s : ℝ, exp (s • v) ∈ special) →
      streak x v ≤ ENNReal.ofReal (B * ‖v‖)

class Tracks : Prop where
  atA [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm} :
    TracksAt (A := A) (t := t)

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
