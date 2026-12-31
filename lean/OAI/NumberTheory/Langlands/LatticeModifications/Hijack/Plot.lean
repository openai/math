module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Band

/-!
# Hijacking plot

Paper 4, 'The price of one coordinate'. Setup and geometry seam.
The larger, outer bracket is valid through the resolution span (huge).
There is also an inner bracket of bounded cost difference. One pin stage
in that bracket per active clock victim. An additional fact about the
stage compared to the setup for seed pricing (`Spot`): the detector
itself enters the stage through *the* pivot.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hijack
open Pin Digit Real Fr Traj Rates
set_option autoImplicit false

universe u
variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Choosing the instance of the stage specialized to the detector. -/
def Central (s : Stage p ι) (f : Fr p ι) : Prop :=
  deck f ≤ deck s.cell.lower ⊔ Submodule.span _ {s.cell.frame.val.col s.pivot}

/-- Trajectory inside a large bracket. -/
structure Camouflaged (E : Env p ι) (lo hi : ℝ → Fr p ι) (L : ℝ)
    (y : Traj p ι) : Prop where
  step : StepOn y.M (slit p)
  eq : E.Λ = y.Λ
  lower : SubTo L hi y.M
  upper : SubTo L y.M lo

/-- Hijack setup. `B` bounds the inner-stage variance spread;
a constant independent of the year. -/
structure Plot (y : Traj p ι) (J : Pin) (B : ℝ) (m : Micro) (u : ℝ) where
  E : Env p ι
  lo : ℝ → Fr p ι
  hi : ℝ → Fr p ι
  /-- The low-cost inner bracket. -/
  inner : ℝ → Fr p ι
  spot : ℝ → Stage p ι
  pos : 0 < Rates.span m u
  op : J.Open
  short : J.hi ≤ J.lo * p
  bracket : E.Bracket m.coarse lo hi
  loB : Fr.Bounds E.g E.b lo (Rates.span m u)
  hiB : Fr.Bounds E.g E.b hi (Rates.span m u)
  center : Camouflaged E lo hi (Rates.span m u) y
  rate : Fr.rate E.g y.M = E.base
  step : StepOn inner (slit p)
  front : SubTo (Rates.span m u) y.M inner
  back : SubTo (Rates.span m u) inner lo
  narrow : E.base - Fr.rate E.g inner ≤ B
  step_spot : StepOn spot (slit p)
  anchor {v} : v ∈ slit p → J.On p v →
    (spot v).Set (inner v) (hi v) (Rates.span m u * exp (-v)) ∧
    Central (spot v) (y.M v)

variable {y : Traj p ι} {J : Pin} {B : ℝ} {m : Micro} {u : ℝ}
  (P : Plot y J B m u)

/-- A customer at test duration t with short temperature c and axis depth d. -/
structure Plot.Hit (t c d : ℝ) (x : Traj p ι) : Prop where
  safe : Camouflaged P.E P.lo P.hi (Rates.span m u) x
  close : SubTo c x.M y.M
  clear : SubTo t x.M P.inner
  turn {v} : v ∈ slit p → J.On p v →
    (P.spot v).Turn (x.M v) (J.cap * exp (-v)) ((p : ℝ)^(J.shift p v) * d) True
  le : t ≤ J.cap
  fit : J.hi * d ≤ t
  depth : 0 ≤ d

abbrev FrameFit (m : Micro) (u t c : ℝ) :=
  t ∈ Set.Icc 0 (Rates.span m u) ∧ c ∈ Set.Icc 0 t

/-- Quoting the market. -/
structure Offer (P : Plot y J B m u) where
  ask : ℝ → ℝ → Quote P.E
  /-- Variance difference. -/
  diff : ℝ
  area : ℝ
  diff_mem : diff ∈ Set.Icc 0 B
  area_le : J.width ≤ J.hi * area
  time (t c) : (ask t c).t = t
  pair {t c t' c'} : FrameFit m u t c → FrameFit m u t' c' →
    (ask t c).Pair (ask t' c') m.coarse
  norm {t c} : FrameFit m u t c →
    (ask t c).normSq = diff * (c^2 - t^2)
  metric {t c t' c'} : FrameFit m u t c → FrameFit m u t' c' →
    (ask t c).sq (ask t' c') ≤ diff * ((c-c')^2 - (t-t')^2)
  self {t c} : FrameFit m u t c →
    (ask t c).Heard m u 0 y (diff * (c-t))
  hit {t c d x} : FrameFit m u t c → P.Hit t c d x →
    (ask t c).Heard m u 0 x (diff * (c-t) - area*t + J.width*d)

class OfferAPI (p : Nat.Primes) : Prop where
  offer {ι : Type} [Fintype ι] [DecidableEq ι]
      {y : Traj p ι} {J B m u} (P : Plot y J B m u) : Nonempty (Offer P)

end OAI.NumberTheory.Langlands.LatticeModifications.Hijack
