module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Scalar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid
public import OAI.Combinatorics.Langlands.RankUnit
public import OAI.NumberTheory.Langlands.ScoreSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Bills

Proxy fee accounting for a generic cut and its local counterparts, in the
emitter-tape slots that the graded transmission step produces for the forward
argument. A bounded bill will do three jobs:

* As age (and width) tend to zero, it gives vanishing discrepancy between
  generic and corresponding local pairings (used in singleton calibration).
* As duration grows to infinity, it gives vanishing discrepancy relative to
  local mass (used for specializing).
* It yields price control for probes (via also the radix price theory).
-/

@[expose] public section

noncomputable section

open Filter ProbabilityTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery

open Combinatorics.Langlands

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} (t : ETape P L)

/-- Generic slot top. -/
abbrev box (w : ℝ) (B : Box L) : (t.T w).Cut := (t.evG B w).range

abbrev Cell (w : ℝ) (B : Box L) := RankUnit (box t w B)

abbrev Win (w : ℝ) (p : Nat.Primes) (a b : ℝ) :=
  Sb (P.reduce p a b (t.T w).obj)

abbrev Bay (w : ℝ) (B : Box L) (p : Nat.Primes) (a b : ℝ) :=
  RankUnit (P.sp p a b (t.T w) (box t w B))

def tariff (w : ℝ) (B : Box L) :=
  B.mass * B.band.lower * (w + B.age * Real.log (2 / B.band.len))

variable [R.Full]

/-- A bill for a generic/local pair, given a proxy. Errors in total units. -/
structure Receipt (w : ℝ) (B : Box L) (p : Nat.Primes) (a b : ℝ)
    (g : (t.T w).Cut) (l : Win t w p a b) (V : (t.T w).Cut)
    (err fee : ℝ) : Prop where
  inside : V ≤ box t w B
  generic : rdist g V ≤ err
  paid : Paid _ V fee
  wet : rdist l (P.sp p a b (t.T w) V) ≤ (b-a) * err + fee

/-- Uniform bill (local witnesses can vary).
We will have good primes, so it implies a generic proxy result as well. -/
def Bill (U : Set Nat.Primes)
    (g : ∀ w, Box L → (t.T w).Cut) (l : ∀ w, Box L → ∀ p a b, Win t w p a b) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ {w : ℝ} {B : Box L}, B.mass < w →
    ∀ {p}, p ∈ U → ∀ {a b}, a < b →
      ∃ V, Receipt t w B p a b (g w B) (l w B p a b) V (ε * B.mass) (C * tariff w B)

/-- Generic and own local directions. -/
structure Twin where
  dry : ∀ w B, Score2 (Cell t w B)
  wet : ∀ w B p a b, Score2 (Bay t w B p a b)

variable {t}


structure Twin.Valid (x : Twin t) (U : Set Nat.Primes) : Prop where
  dry (w : ℝ) (B : Box L) : B.mass < w → (x.dry w B).law = gaussianReal 0 1
  wet (w : ℝ) (B : Box L) (p a b) : B.mass < w → p ∈ U → a < b →
    (x.wet w B p a b).law = gaussianReal 0 1
  bill (s : ℝ) : Bill t U
    (fun w B => ((x.dry w B).ge s).val)
    (fun w B p a b => ((x.wet w B p a b).ge s).val)

class WashPair : Prop where
  thin {R : Arith} [R.Full] {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
      (valid : t.Valid) (hm : t.mult = 1)
      {U : Set Nat.Primes} {x y : Twin t}
      (hx : x.Valid U) (hy : y.Valid U)
      {p : Nat.Primes} (hp : p ∈ U) {a b : ℝ} (hab : a < b)
      (w : ℕ → ℝ) (B : ℕ → Box L)
      (fit : ∀ n, (B n).mass < w n)
      (band : ∀ n, (B n).band = (B 0).band)
      (slim : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n =>
        (x.wet (w n) (B n) p a b).pair (y.wet (w n) (B n) p a b)
          - (x.dry (w n) (B n)).pair (y.dry (w n) (B n)))
      atTop (𝓝 0)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery
