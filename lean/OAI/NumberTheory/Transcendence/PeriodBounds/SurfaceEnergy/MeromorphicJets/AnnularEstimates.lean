module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.GraphEvaluation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SphereDegree

/-!
# Annulus input (§C.3 *Arithmetic estimates*)

`AnnulusConstruction` states the annulus graph in the two affine coordinate charts
on the Riemann sphere, transition of the tautological line given explicitly.

`MarkedBlock` is an internal API for the chord filling.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel.CAT Set Metric Filter
open scoped Topology unitInterval

/-- The two-hole (annulus) configuration of width a.
false is z, true is y = exp(a)/z. -/
def rings (a : ℝ) : Bool → Port (OnePoint ℂ)
  | false => ⟨Sail.land, 0⟩
  | true => ⟨Sail.sea, -a⟩

/-- Frames on O(-1). -/
structure Petal (s : Seed (OnePoint ℂ) Bool) : Prop where
  z (x) (hx : x ∈ Sail.land.target) : s.line.Frame (s.portFrame false) x
  y (x) (hx : x ∈ Sail.sea.target) : s.line.Frame (s.portFrame true) x
  transition (w : ℂ) (hw : w ≠ 0) : s.portFrame false w = w * s.portFrame true w

class AnnulusConstruction : Prop where
  legal {a : ℝ} (ha : 0 < a) : Legal (rings a)
  exists_petal : ∃ s, Petal s
  petal_good {a : ℝ} (ha : 0 < a) {s} (hs : Petal s) : s.Good (rings a)
  formula {a : ℝ} (ha : 0 < a) {s} (hs : Petal s) (i j : Bool) (m l : ℕ) :
    s.G (rings a) i j m l =
      if i ≠ j ∧ m = l then
        (Real.exp (-a * (if i then (m : ℝ) else (m : ℝ) + 1)) : ℂ)
      else 0

/-- log distance from inner boundary, normalized and clamped. -/
def hue (a : ℝ) (x : OnePoint ℂ) : I :=
  x.elim 1 fun z => step (Real.log ‖z‖ / a)

def tint (a : ℝ) {X : Type*} [MetricSpace X] [Space X] (b : Bool → X)
    (x : OnePoint ℂ) : X :=
  chord (b false) (b true) (hue a x)

universe u

class MarkedBlock : Prop where
  legal {a : ℝ} (ha : 0 < a) : Legal (rings a)
  filled {a : ℝ} (ha : 0 < a) {X : Type u} [MetricSpace X] [Space X] [WSpace X] (b : Bool → X) :
    Filled (rings a) b (tint a b)
  rim {a : ℝ} (ha : 0 < a) {X : Type u} [MetricSpace X] [Space X] (b : Bool → X)
      (i : Bool) (s : ℝ) (z : Circle) :
    tint a b ((rings a i).read s z) =
      chord (b i) (b (!i)) (step (s/a))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
