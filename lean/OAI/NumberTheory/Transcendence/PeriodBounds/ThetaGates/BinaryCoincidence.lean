module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CoincidenceBounds

/-!
# Binary coincidence disk

Statement: `Inlet`. Together with `CoincidenceEstimates` gives the coincidence disk
results as in the disk paragraph of the transversality proof
of *Arithmetic estimates* (original scale and disk pair).
Also a couple of clarifications on *p-adic Schanuel*:
strict version of “within” for the radial disk, and log sum normalization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open Filter Metric Set MeasureTheory OAI.Analysis.Harmonic
open scoped BigOperators Topology ComplexConjugate

namespace CoincidenceDiskLaws

def dyadicScaleBound (k : ℝ) (p : ℕ) := k^4 / 2 ≤ 2^p ∧ (2:ℝ)^p ≤ k^4

def strict (q : ℕ) (t : ℝ) (h : ℂ → ℂ) : Set Circle :=
  {ζ | ∃ j ∈ rows q, dist (h ζ) (pt q j) < Real.exp (-t)}

structure Strike (ε R : ℝ) (q : ℕ) (t : ℝ) (h : ℂ → ℂ) : Prop where
  hit : Hit ε R q t h
  maps : MapsTo h (closedBall 0 1) (domain R q t)
  strict_cost : circleMeasure.real (strict q t h)ᶜ ≤ ε
  events : MeasurableSet (good q t h) ∧ MeasurableSet (strict q t h)
  sub : strict q t h ⊆ good q t h

end CoincidenceDiskLaws

open CoincidenceDiskLaws

structure Inlet : Prop where
  plus : CoincidenceEstimates

  row (q : ℕ) (hq : 0 < q) (z : ℂ) :
    (∃ j ∈ rows q, z = pt q j) ↔
      (∃ y : ℝ, |y| ≤ 1/2 ∧ (∃ j : ℤ, y = j / (q:ℝ)) ∧ z = 1/2 + Complex.I*y)

  exists_bracing (k : ℝ) (hk : 1 ≤ k) : ∃ p, dyadicScaleBound k p

  /-- Thus dyadicScaleBound entails the hypotheses of the estimates. -/
  regime : ∀ᶠ k in atTop, ∀ p, dyadicScaleBound k p →
    let q : ℕ := 2^p
    0 < p ∧ 0 < q ∧ Real.log (4*(q:ℝ)) ≤ depth k ∧
    depth k ≤ q ∧ depth k / q ≤ 2 * (depth k / k^4)

  reflect (z : ℂ) (q : ℕ) (j : ℤ) : dist (1 - conj z) (pt q j) = dist z (pt q j)
  denom (p : ℕ) (hp : 0 < p) (j : ℤ) :
    ∃ a b : ℤ, pt (2^p) j = (a + b * Complex.I) / (2:ℂ)^p

  packet {k : ℝ} {p : ℕ} (hp : 0 < p) (br : dyadicScaleBound k p)
      {ε R : ℝ} (hR : 0 ≤ R) {h} (hit : Hit ε R (2^p) (depth k) h) :
    Packet 2 k ε (1+R) h (fun z => 1 - conj (h z)) p

  radial (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ q : ℕ, 0 < q → ∀ t, Real.log (4*q) ≤ t → t ≤ q →
      GeometricPeriods R q t ∧
      (∀ μ, HasLaw (domain R q t) 0 μ → μ.real (sphere 0 R) < ε/2) ∧
      ∀ f, ChartDisk (domain R q t) 0 f →
        ∀ᶠ r : ℝ in 𝓝[<] 1, Strike ε R q t (fun z => f (r*z))

  remaining {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : Real.log (4*q) ≤ t)
      {j} (hj : j ∈ rows q) {z} (hz : dist z (pt q j) = radius t) :
    let s := (rows q).erase j
    let g i := Real.log (|((i-j:ℤ):ℝ)| / (2*q))
    let f i := Real.log (dist z (pt q i))
    (-8 ≤ 𝔼 i ∈ s, g i) ∧ (𝔼 i ∈ s, g i) ≤ 𝔼 i ∈ s, f i

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
