module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ShiftedGrids
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LatticeHoles

/-!
# A packet of arithmetic correction data

Interface useful for *Arithmetic estimates* §F13. Both the phase argument and prediction of the
step labels can use a single correction (bounded in mean square). Outer
failures are included in the cost.
-/

@[expose] public section

noncomputable section

open Metric Filter Set
open scoped UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.Analysis.Harmonic MeasureTheory
open scoped BigOperators

namespace Level

variable (l : Level)

def coarse (P : ℕ) (s : l.S) : Plane ℤ := fun i => ⌊l.spos P s i⌋

def query (P : ℕ) (τ : ℍ) (s : l.S) : ℂ :=
  Z τ (fun i => Int.fract (l.spos P s i))

def read (b : Frame) (n : l.F → Plane ℤ) (s : l.S) : l.A :=
  (l.split b s).2 + red l.N (n (l.split b s).1)

structure Audible (b : Frame) (P : ℕ) (τ : ℍ)
    (n : Circle → l.F → Plane ℤ) (k C : ℝ) where
  q : ℂ → l.S → ℂ
  a : Circle → l.S → ℂ
  holo : DifferentiableOn ℂ q (ball 0 1)
  trace : Trace q a
  center : q 0 = l.query P τ
  d : Circle → ℝ
  int : Integrable d OAI.Analysis.Harmonic.circleMeasure
  mean : (∫ ζ, d ζ ∂OAI.Analysis.Harmonic.circleMeasure) ≤ C
  packet (ζ) : 1 ≤ d ζ ∧
    ∃ (j : l.S → Plane ℤ) (p : l.S → ℂ),
      (∀ s t, l.read b (n ζ) s = l.read b (n ζ) t → j s = j t →
        l.coarse P s = l.coarse P t ∧ p s = p t) ∧
      (𝔼 s, ‖inc (j s)‖^2) ≤ d ζ ∧
      (𝔼 s, ‖p s‖^2) ≤ d ζ ∧
      (∀ s, dist (a ζ s) (p s) ≤ Real.exp (-2*k))

end Level

class ArithmeticCorrectionLaws : Prop where
  ok (K : Set ℍ) (hK : IsCompact K) (β : Plane ℝ) (A : ℝ) :
    ∃ C, 1 ≤ C ∧
      ∀ (l : Level) (k : ℝ), 1 ≤ k → ∀ (P : ℕ), P ∣ l.N → Real.sqrt k ≤ A * P →
      ∀ᶠ R in atTop, ∀ τ ∈ K, ∀ (b : Frame) (v : Voyage τ β k R (l.starts b τ)),
        Nonempty (l.Audible b P τ v.knot k C)
  uniform (l : Level) (P : ℕ) (h : P ∣ l.N) :
    ∃ e : l.S ≃ Plane (ZMod (l.N / P)) × Plane (ZMod (P * l.M)),
      ∀ s t, l.coarse P s = l.coarse P t ↔ (e s).1 = (e t).1
  uniform_read (l : Level) (b n) :
    ∃ e : l.S ≃ l.A × l.F, ∀ s, (e s).1 = l.read b n s

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
