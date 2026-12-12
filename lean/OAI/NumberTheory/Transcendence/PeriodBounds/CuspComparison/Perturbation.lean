module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixProjection

/-! # Distinguishing by tiny shears
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

open StateSpace Matrix

def tilt (s : ℝ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
  Matrix.fromBlocks 1 0 (s • 1) 1

/-- Shear displacement on marker tensor target. -/
def jolt {A : Arena} [A.Fold] {t : Therm} (x : StateSpace A t Unit) (s : ℝ) : ℝ :=
  let p := (marker A t).tensor x
  dist (p.act (tilt s)) p

/-- Small shears distinguish. -/
structure SmallPerturbations {α : Type} {A : α → Arena} [∀ i, (A i).Fold]
    {t : Therm} (l : Filter α) (k : α → ℝ)
    (x : ∀ i, StateSpace (A i) t Unit) : Prop where
  fixed (i) (p : StateSpace (A i) t (Unit ⊕ Unit)) :
    Tendsto (fun s => p.act (tilt s)) (𝓝 0) (𝓝 p)
  inert (i) (s : ℝ) : jolt (marker (A i) t) s ≤ t.width * |s|
  detect (β F : ℝ) : 0 < β → β < 1 → 0 ≤ F →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ∀ s : ℝ, 0 < s → s ≤ 1 →
      Real.log (1 / s) ≤ F * (k i) ^ β →
      c * √(Real.log (k i)) ≤ jolt (x i) s
  fast (β : ℝ) : 0 < β → β < 1 →
    Tendsto (fun i => jolt (x i) (Real.exp (- ((k i) ^ β)))) l atTop

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
