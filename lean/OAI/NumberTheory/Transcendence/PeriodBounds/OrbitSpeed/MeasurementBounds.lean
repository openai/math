module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Meter supplements

Literal GL speed specialization and diagonal skew and Hermitian calculations (§G2).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open NormedSpace Filter SurfaceEnergy
open scoped Topology Matrix.Norms.Frobenius

namespace Shell

def part (α γ : ℝ) (z : ℂ) : Two :=
  (1/2 : ℝ) • (l α γ z + star (l α γ z))

def swap : Two := l 1 1 1

variable [Digit] {A : Arena} {t : Therm}

structure OrbitMeasurementBounds : Prop where
  exponential {ι : Type} [Fintype ι] [DecidableEq ι]
      {x : ComplexState A t ι} {B D} (M : Formula general glCoord x B D) (v : Matrix ι ι ℂ) :
    (∀ s : ℝ, (exp (s • v)).det ≠ 0) ∧ HasDerivAt (fun s : ℝ => exp (s • v)) v 0 ∧
    Tendsto (fun s : ℝ => dist (x.wire (exp (s • v))) x ^ 2 / s ^ 2) (𝓝[≠] 0) (𝓝 (D.p v v))
  skew {a : ComplexState A t Unit} (ha : a.Maxwell)
      {B D} (M : Formula general glCoord (pair a a) B D) {v : Two} (h : star v = -v) :
    D.p v v = 0 ∧ ∀ w, D.b v w = 0
  pairing {a : ComplexState A t Unit}
      {B D} (M : Formula general glCoord (pair a a) B D) (hB : Appraisal B) (α γ : ℝ) :
    D.b (part α γ 1) (part α γ Complex.I) = 0

end Shell

open Shell

structure OrbitMeasurementLaws : Prop where
  atA [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm} :
    OrbitMeasurementBounds (A := A) (t := t)
  flip : swap = fun i j => if i = j then 0 else 1
  swap_sq : swap * swap = 1
  parts (α γ : ℝ) :
    swap * part α γ 1 = part α γ 1 * swap ∧
      swap * part α γ Complex.I = -(part α γ Complex.I) * swap
  eigenvalues (α γ : ℝ) {z : ℂ} (hz : z = 1 ∨ z = Complex.I) (v : ℂ) :
    (v • (1 : Two) - part α γ z).det =
      (v - (α + γ) / 2) * (v + (α + γ) / 2)

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
