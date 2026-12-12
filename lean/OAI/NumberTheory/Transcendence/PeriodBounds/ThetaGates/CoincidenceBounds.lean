module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CoincidenceDisk
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PuncturedDomains

/-!
# Coincidence disk: additional statements
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open Set Metric Filter MeasureTheory OAI.Analysis.Harmonic
open scoped Topology ComplexConjugate

namespace CoincidenceDiskLaws

def Scale (p : ℕ) (k : ℝ) (m : ℕ) : Prop :=
  (p:ℝ)^m ≤ k^2 ∧ k^2 < (p:ℝ)^(m+1)

def depth (k : ℝ) : ℝ := k^(3/2:ℝ)

def port (h : ℂ → ℂ) (z : ℂ) := poly (h z)
def starboard (h : ℂ → ℂ) (z : ℂ) := poly (1 - conj (h z))

def good (q : ℕ) (t : ℝ) (h : ℂ → ℂ) : Set Circle :=
  {ζ | ∃ j ∈ rows q, dist (h ζ) (pt q j) ≤ Real.exp (-t)}

structure Packet (p : ℕ) (k ε R : ℝ) (f g : ℂ → ℂ) (n : ℕ) : Prop where
  left : DiffContOnCl ℂ f (ball 0 1)
  right : DiffContOnCl ℂ (fun z => conj (g z)) (ball 0 1)
  left_zero : f 0 = 0
  right_zero : g 0 = 1
  left_maps : MapsTo f (closedBall 0 1) (closedBall 0 R)
  right_maps : MapsTo g (closedBall 0 1) (closedBall 0 R)
  budget : (p:ℝ)^n ≤ k^4
  cost : circleMeasure.real {ζ | ¬ ∃ a b : ℤ,
    let u := (a + b * Complex.I) / (p:ℂ)^n
    dist (f ζ) u ≤ R * Real.exp (-(k^(3/2:ℝ))) ∧
    dist (g ζ) u ≤ R * Real.exp (-(k^(3/2:ℝ)))} ≤ ε

structure Certificate (ε R C : ℝ) (p : ℕ) (k : ℝ) (m : ℕ) (h : ℂ → ℂ) : Prop where
  scale : Scale p k m
  hit : Hit ε R (p^m) (depth k) h
  fg :
    DiffContOnCl ℂ (port h) (ball 0 1) ∧
    DiffContOnCl ℂ (fun z => conj (starboard h z)) (ball 0 1) ∧
    port h 0 = 0 ∧ starboard h 0 = 1 ∧
    MapsTo (port h) (closedBall 0 1) (closedBall 0 C) ∧
    MapsTo (starboard h) (closedBall 0 1) (closedBall 0 C)
  bound : (p:ℝ)^(2*m) ≤ k^4
  measurable : MeasurableSet (good (p^m) (depth k) h)
  close : ∀ ζ : Circle, ∀ j ∈ rows (p^m), dist (h ζ) (pt (p^m) j) ≤ Real.exp (-depth k) →
    let u := poly (pt (p^m) j)
    dist (port h ζ) u ≤ C * Real.exp (-depth k) ∧
    dist (starboard h ζ) u ≤ C * Real.exp (-depth k) ∧
    (p^m)^2 = p^(2*m) ∧
    ∃ a b : ℤ, u = (a + b * Complex.I) / (p:ℂ)^(2*m)

structure GeometricPeriods (R : ℝ) (q : ℕ) (t : ℝ) : Prop where
  bay : ExteriorBallDomain (domain R q t)
  center : 0 ∈ domain R q t
  inside (j : ℤ) (hj : j ∈ rows q) : closedBall (pt q j) (radius t) ⊆ ball 0 R
  separated (i j : ℤ) (hne : i ≠ j) : 2 * radius t < dist (pt q i) (pt q j)
  connected : IsPreconnected (domain R q t)
  edge : frontier (domain R q t) ⊆
    sphere 0 R ∪ {z | ∃ j ∈ rows q, dist z (pt q j) = radius t}
  potential_mean : ∀ μ, HasLaw (domain R q t) 0 μ →
    Integrable (potential q) μ ∧ ∫ z, potential q z ∂μ = potential q 0

end CoincidenceDiskLaws

open CoincidenceDiskLaws

structure CoincidenceEstimates : Prop where
  main : CoincidenceDiskLaws
  bays : PlanarBoundaryLaws

  shore {R : ℝ} (hR : 2 ≤ R) {q : ℕ} (hq : 0 < q) {t} (ht : Real.log (4*q) ≤ t) :
    GeometricPeriods R q t
  spacing (q : ℕ) (i j : ℤ) :
    dist (pt q i) (pt q j) = |((i-j:ℤ):ℝ)| / q
  reflection (q : ℕ) (j : ℤ) : pt q j = 1 - conj (pt q j)
  derivative (S : ℝ) : ∀ z ∈ closedBall (0:ℂ) S, ‖deriv poly z‖ ≤ 4*S+1
  rest {q : ℕ} (hq : 0 < q) {t} (ht : Real.log (4*q) ≤ t)
      (j : ℤ) (hj : j ∈ rows q) (z : ℂ) (hz : dist z (pt q j) = radius t) :
    -4 ≤ (∑ i ∈ (rows q).erase j, Real.log (dist z (pt q i))) / (rows q).card
  depth_pos (k : ℝ) (hk : 0 < k) : 0 < depth k
  largest (p : ℕ) (hp : 1 < p) (k : ℝ) (m : ℕ) :
    Scale p k m ↔ IsGreatest {n : ℕ | (p:ℝ)^n ≤ k^2} m
  regime (p : ℕ) (hp : 1 < p) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ k in atTop, ∀ m, Scale p k m →
      let q := p^m
      0 < q ∧ Real.log (4*(q:ℝ)) ≤ depth k ∧ depth k ≤ q ∧ 0 < depth k / q ∧ depth k / q ≤ δ

  make (p : ℕ) (hp : 1 < p) (R : ℝ) :
    ∃ C, 1 ≤ C ∧ ∀ {ε k : ℝ}, 0 < k → ∀ {m}, Scale p k m →
      ∀ {h}, Hit ε R (p^m) (depth k) h → Certificate ε R C p k m h

  certify {ε R C p k m h} (c : Certificate ε R C p k m h) :
    Packet p k ε C (port h) (starboard h) (2*m)
  packets (p : ℕ) (hp : 1 < p) (ε : ℝ) (hε : 0 < ε) :
    ∃ R, 1 ≤ R ∧ ∀ᶠ k : ℝ in atTop, ∀ m, Scale p k m →
      ∃ f g, Packet p k ε R f g (2*m)

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
