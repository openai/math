module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements

/-!
# §G4: Conservation by sweeping (*Arithmetic estimates*)

Statements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open Filter Topology
open scoped ENNReal

open Vec

/-! ## Sweeping -/

section
variable [Digit]
variable {α : Type} {A : α → Arena} {t : Therm}

/-- A sweepable pair in cap interval t.
Uniform localization at scale k; §D–E units, i.e. not yet macroscopic. -/
structure Sweepable (P : PairGauge) (l : Filter α) (k : α → ℝ)
    (x y : ∀ i, ComplexState (A i) t Unit) : Prop where
  fst : ∃ b, ∀ᶠ i in l, (x i).Maxwell ∧ (x i).Close b (k i)
  snd : ∃ b, ∀ᶠ i in l, (y i).Maxwell ∧ (y i).Close b (k i)
  orbit : ∀ᶠ i in l, OrbitLip (pair (x i) (y i))
  cost : Tendsto (fun i => k i / Real.log (k i) * P.H (x i) (y i)) l (𝓝 0)

/-- Length and defect conclusions are additive, even when each term
is unbounded in macroscopic units. -/
structure SweepTheorem (A : α → Arena) (t : Therm)
    (P : PairGauge) (l : Filter α) (k : α → ℝ) : Prop where
  length {x y : ∀ i, ComplexState (A i) t Unit} (h : Sweepable P l k x y) :
    Tendsto (fun i => ((x i).length - (y i).length) / Real.log (k i)) l (𝓝 0)
  comparison {x y x' y' : ∀ i, ComplexState (A i) t Unit}
      (h : Sweepable P l k x y) (h' : Sweepable P l k x' y') (s : ℝ) (hs : 0 ≤ s) :
    (∀ᶠ i in l, (x i).Ds s (x' i) < ∞ ∧ (y i).Ds s (y' i) < ∞) ∧
    Tendsto (fun i =>
      (((x i).Ds s (x' i)).toReal - ((y i).Ds s (y' i)).toReal) / Real.log (k i)) l (𝓝 0)

end

/-- *Arithmetic estimates* §G.4 (Theorem G.4 and Corollary G.5).
In particular applies along any ultrafilter. -/
class SweepClaim : Prop where
  meter [Digit] : Matches gauge
  sweep [Digit] {α : Type} (A : α → Arena)
      [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold] [∀ i, (A i).Spry]
      (t : Therm) (ht : 0 < t.width)
      (P : PairGauge) (hP : Matches P)
      (l : Filter α) (k : α → ℝ) (hk : Tendsto k l atTop) :
    SweepTheorem A t P l k

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
