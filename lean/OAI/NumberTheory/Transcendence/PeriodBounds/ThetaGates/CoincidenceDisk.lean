module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.DiskExcursions

/-!
# Coincidence disk

Comparing two parameters at a row of points along a line and controlling
outer-circle harmonic measure, *p-adic Schanuel* appendix.

Statement: `CoincidenceDiskLaws`.
-/

@[expose] public section

noncomputable section

open Metric Filter Set
open scoped Matrix MatrixGroups Topology UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.Analysis.Harmonic MeasureTheory
open scoped BigOperators ComplexConjugate

namespace CoincidenceDiskLaws

def poly (z : ℂ) := 2*z^2 - z

def rows (q : ℕ) : Finset ℤ :=
  Finset.Icc (-((q/2:ℕ):ℤ)) ((q/2:ℕ):ℤ)

def pt (q : ℕ) (j : ℤ) : ℂ := 1/2 + Complex.I*((j:ℂ)/q)

def potential (q : ℕ) (z : ℂ) : ℝ := 𝔼 j ∈ rows q, Real.log (dist z (pt q j))

def radius (t : ℝ) : ℝ := Real.exp (-t) / 2

def domain (R : ℝ) (q : ℕ) (t : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ < R ∧ ∀ j ∈ rows q, radius t < dist z (pt q j)}

structure Hit (ε R : ℝ) (q : ℕ) (t : ℝ) (h : ℂ → ℂ) : Prop where
  holo : DiffContOnCl ℂ h (ball 0 1)
  center : h 0 = 0
  bound : MapsTo h (closedBall 0 1) (closedBall 0 R)
  cost : circleMeasure.real {ζ | ¬ ∃ j ∈ rows q, dist (h ζ) (pt q j) ≤ Real.exp (-t)} ≤ ε

end CoincidenceDiskLaws

open CoincidenceDiskLaws

/-- Coincidence construction, with quantitative estimates for the punctured-disk harmonic
measure. *p-adic Schanuel* appendix L11409–11441, also disks used at *Arithmetic estimates* G7. -/
class CoincidenceDiskLaws : Prop where
  onLine (y : ℝ) :
    poly (1/2 + Complex.I*y) = -2*(y:ℂ)^2 + Complex.I*y
  line (z : ℂ) : z = 1 - conj z ↔ z.re = 1/2
  poly_holo : Differentiable ℂ poly ∧ Differentiable ℂ (fun z => conj (poly (1 - conj z)))
  poly_values : poly 0 = 0 ∧ poly 1 = 1
  row_mem (q : ℕ) (j : ℤ) : j ∈ rows q ↔ 2 * |j| ≤ q
  row_denom (q : ℕ) (j : ℤ) (hq : 0 < q) :
    poly (pt q j) = (((-2 * j^2:ℤ):ℂ) + Complex.I * ((j * q : ℤ):ℂ)) / ((q^2:ℕ):ℂ)

  half_denom (n : ℕ) (a : ℤ) : (a:ℝ) / ((5^n:ℕ):ℝ) ≠ 1/2
  logs : ∃ C : ℝ, ∀ q : ℕ, 0 < q → ∀ t, Real.log (4*q) ≤ t → t ≤ q →
    |potential q 0| ≤ C ∧
    (∀ j ∈ rows q, ∀ z : ℂ, dist z (pt q j) = radius t →
      -C ≤ potential q z ∧
      -C * (t / q) ≤ Real.log (dist z (pt q j)) / (rows q).card ∧
      Real.log (dist z (pt q j)) ≤ 0) ∧
    (∀ z : ℂ, 1 < ‖z‖ → Real.log (‖z‖ - 1) ≤ potential q z)
  spacing : ∃ C : ℝ, ∀ q : ℕ, 0 < q → ∀ t, Real.log (4*q) ≤ t →
    ∀ j ∈ rows q, ∀ z : ℂ, dist z (pt q j) = radius t →
      (∀ i, i ≠ j →
        dist z (pt q j) < dist z (pt q i) ∧
          Real.log (|((i-j:ℤ):ℝ)| / (2*q)) ≤ Real.log (dist z (pt q i))) ∧
      -C ≤ (∑ i ∈ (rows q).erase j, Real.log (|((i-j:ℤ):ℝ)| / (2*q))) / (rows q).card
  small (A : ℝ) : Tendsto (fun k => A / Real.sqrt k) atTop (𝓝 0)
  harmonic (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ q : ℕ, 0 < q → ∀ t, Real.log (4*q) ≤ t → t ≤ q →
    ExteriorBallDomain (domain R q t) ∧ 0 ∈ domain R q t ∧
    ∀ μ, HasLaw (domain R q t) 0 μ → μ.real (sphere 0 R) ≤ ε
  poly_near {q : ℕ} (hq : 0 < q) (j) (hj : j ∈ rows q) (z : ℂ)
      (δ : ℝ) (hδ : δ ≤ 1) (hz : dist z (pt q j) ≤ δ) :
    dist (poly z) (poly (pt q j)) ≤ 10 * δ ∧
    dist (poly (1 - conj z)) (poly (pt q j)) ≤ 10 * δ

  regime (A : ℝ) (hA : 0 < A) :
    ∀ᶠ k : ℝ in atTop, ∀ q : ℕ, k^2 / A ≤ q → q ≤ k^2 →
    let t := k * Real.sqrt k
    0 < q ∧ Real.log (4*q) ≤ t ∧ t ≤ q ∧ t / q ≤ A / Real.sqrt k
  disk (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ q : ℕ, 0 < q → ∀ t, Real.log (4*q) ≤ t → t ≤ q →
    ∃ h, Hit ε R q t h
  radial (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ q : ℕ, 0 < q → ∀ t, Real.log (4*q) ≤ t → t ≤ q →
    ∀ f, ChartDisk (domain R q t) 0 f →
      ∀ᶠ r : ℝ in 𝓝[<] 1, Hit ε R q t (fun z => f (r*z))

  topPower (p : ℕ) (hp : 1 < p) (k : ℝ) (hk : 1 ≤ k) :
    ∃ n : ℕ, (p:ℝ)^n ≤ k^2 ∧ k^2 < (p:ℝ)^(n+1)
  pair (p : ℕ) (hp : 1 < p) (ε : ℝ) (hε : 0 < ε) :
    ∃ R, 1 ≤ R ∧
      ∀ᶠ k : ℝ in atTop, ∀ m : ℕ, (p:ℝ)^m ≤ k^2 → k^2 < (p:ℝ)^(m+1) →
      ∃ (n : ℕ) (f g h : ℂ → ℂ),
        DiffContOnCl ℂ f (ball 0 1) ∧
        DiffContOnCl ℂ (fun z => conj (g z)) (ball 0 1) ∧
        f 0 = 0 ∧ g 0 = 1 ∧
        MapsTo f (closedBall 0 1) (closedBall 0 R) ∧
        MapsTo g (closedBall 0 1) (closedBall 0 R) ∧
        n = 2 * m ∧ (p:ℝ)^n ≤ k^4 ∧
        f = (fun z => poly (h z)) ∧ g = (fun z => poly (1 - conj (h z))) ∧
        circleMeasure.real {ζ | ¬ ∃ a b : ℤ,
          let u := (a + b * Complex.I) / (p:ℂ)^n
          dist (f ζ) u ≤ R * Real.exp (-(k^(3/2:ℝ))) ∧
          dist (g ζ) u ≤ R * Real.exp (-(k^(3/2:ℝ)))} ≤ ε

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
