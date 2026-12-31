module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Pin
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Loupe
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Quote

/-!
# Geometry needed for axial probes

This is a **numerical interface only**, on *one recut* and *one coordinate*.
`Available` asserts availability of certain small pin bands. Their evaluation
must be compatible with scaling on a radial line (worker prices) and with
oscillating the temperatures (scanner comparisons). The depths and clocks
are literal here, with no division by a gauge and without unfolding clocks.
The far endpoint `J.depth` indicates depth available on this axis, *not* the
test depth. Tests use vectors in the inner box `seats z gap`.

Corresponds to P4 `rates:coordinate` through (but not including)
estimation of the CAT(0) response.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin

open Traj FieldSetup Digit Real
open Rates

/-- Use only tests at valued depths. -/
def Pitched {α : Type*} (p : Nat.Primes) (d : α → ℝ) : Prop :=
  ∀ i, ∃ r : ℚ, d i = logP p * r

def seats {α : Type*} (z : α → ℝ) (gap : ℝ) : Set (α → ℝ) :=
  Set.Icc z (z + fun _ => gap / 2)

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
variable {w : S.Reading} (X : q.Loupe w)

/-- Test for exactness (applied only when membership in `shell d` is known). -/
def Target (y : q.Pair) (d : S.clock.Osc → ℝ) : Prop :=
  ∀ i h, X.Hits y i h → h ≤ d i

variable (s : Bool) (t : S.clock.Color) (m : Micro) (u : ℝ)
variable (z : S.clock.Osc → ℝ) (gap : ℝ)

/--
An offer of all knobs in one pin band. Tests in this definition
are always at a common label (without the plaque jitter).
-/
structure Offer (X : q.Loupe w) (s : Bool) (t : S.clock.Color) (m : Micro) (u : ℝ)
    (z : S.clock.Osc → ℝ) (gap : ℝ) (i : S.clock.Osc) (j : ℝ) (J : Pin) where
  E : Env p (S.Idx (S.clock.reads i.1))
  base : ℝ
  le : base ≤ m.lg ^ 100
  ask : Knob → Quote E
  time {x} (hx : J.Fits x) : (ask x).t = x.h
  pair {x x'} (hx : J.Fits x) (hx' : J.Fits x') :
    (ask x).Pair (ask x') m.coarse
  normSq {x} (hx : J.Fits x) :
    (ask x).normSq = J.sq base x 0
  sq {x x'} (hx : J.Fits x) (hx' : J.Fits x') :
    (ask x).sq (ask x') = J.sq base x x'
  heard {x} (hx : J.Fits x) {d} (hd : d ∈ seats z gap) (hp : Pitched p d)
      {y} (hy : y ∈ X.shell d) (he : y.label = X.center.label) :
    ∃ c, (ask x).Heard m u 0
        (((y.site s).traj (S.dial t none) (S.clock.reads i.1)).shift j) c ∧
      J.bill base (d i) x ≤ c ∧
      (Target X y d → J.bill base (d i) x = c)

section
variable {Leg : Type} (c : ClockData Leg)

def clock (t : c.Color) (i : c.Osc) : ℝ := c.len t (c.onset i.1)

/-- Request a band of relative width r from the onset, after recut j. -/
def request (t : c.Color) (z : c.Osc → ℝ) (gap : ℝ)
    (i : c.Osc) (j r : ℝ) : Pin where
  lo := clock c t i * exp (-j)
  hi := clock c t i * exp (-j) * (1+r)
  depth := z i + gap

end

/-- All the bands of interest, through a relative width bound.
All coordinates of this reading owning side s, on this single color. -/
def Available (width : ℝ) : Prop :=
  ∀ i : S.clock.Osc, w i.1 = s →
    ∀ j ∈ Set.Icc (0 : ℝ) (Fintype.card S.clock.Osc),
    ∀ r ∈ Set.Ioc 0 width,
    Nonempty (Offer X s t m u z gap i j (request S.clock t z gap i j r))

end OAI.NumberTheory.Langlands.LatticeModifications.Pin
