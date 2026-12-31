module

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Zoom
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Boiler
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage.Seats
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wet

/-!
# Two-axis paid payload

Definition at one stationary Era chamber. Fix an external plan
`z` (`Primetime.Zoom`) and two narrow torches, one intended on each
axis. The `PairTreaty` confirms:

* Wage amounts, up to scalar calibration.
* Through prescribed poses and crossing, the share of one is
  contained in the share of the other (both directions by choosing
  the axis).
* Through prescribed allowances, calibrated joint capacity estimates.
* Both renewal licences per wage: movement in same axis using XP
  route, and in opposite axis using dry route.

The wage is taken at the high cut (false).
Work in joint station throughout; renewal drivers use unary stations.
This file: syntax only; no theorem licensing any actual activation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lease

open Cuisine Primetime Stereo Tide PIT Supply Emission
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {T : Theme I} {U : UFrame I} {T' : Theme J} {V : UFrame J}
variable {x : Years K T} {y : Years K T'} {t : Twin}
variable {m : T.Records} {n : T'.Records}

variable (z : Zoom t Z)
variable (r : Recipe U (x.lamp m) Z)
variable (k : Bool → XP.Narrow x)

local notation "joint" => m.station U t.face

/-- Booth at the Era records, literal high/low torch plates. -/
def desk (m : T.Records) (k : Bool → XP.Narrow x) : Booth (x.viewer m) :=
  fun i b h => ((k i).duo ∅ 0 m).cut b h

/-- Wage on the chamber. -/
def salary (i : Bool) : Wage U (x.lamp m) Z :=
  r.bonus z.σ.Wide (bay z.σ i) (z.aperture i)
    (fun b => (desk m k i b false).salad U)

theorem salary_eq (i : Bool) :
    salary z r k i = (z.program joint (desk m k) r).wage i := rfl

abbrev wetRoute (U : UFrame I) (m : T.Records) (i : Bool) :=
  wet (m.station U (subface t i)) ((k i).office (subface t i) (z.aperture i) m)
    (z.aperture i)

abbrev dryRoute (t : Twin) (x : Years K T) (U : UFrame I) (m : T.Records) (i : Bool) :=
  dry (m.station U (subface t i)) (x.viewer m)

abbrev royalty (i : Bool) (c : ℝ) : Qty → ℚ → Z → ℝ :=
  fun q b Ω => c * z.xi i q b Ω

variable [GeneralizedBooleanAlgebra Z]

/-- The wage share inside the chamber total.
Record the type once to avoid definitional comparisons when the
two wages differ. -/
def portion (i : Bool) (Ω : Z) (q : Qty) (b : ℚ) (a : Batch (x.machine m).N) :
    Sb (r.total Ω q a).obj :=
  (salary z r k i).share Ω q b a

theorem portion_eq (i : Bool) (Ω : Z) (q : Qty) (b : ℚ) (a : Batch (x.machine m).N) :
    portion z r k i Ω q b a = (salary z r k i).share Ω q b a := rfl

def Income (c : ℝ) :=
  ∀ i, (salary z r k i).Charges joint (royalty z i c)

def Carrier :=
  ∀ i q b b' Ω, z.lease i q b → z.lease (!i) q b' → z.cross i q b b' Ω →
    ∀ {a y h w}, Swell (x.machine m) joint q a y h w →
      portion z r k i Ω q b a ≤ portion z r k (!i) Ω q b' a

def Samples :=
  ∀ i q b b' Ω, z.lease i q b → z.lease (!i) q b' → z.cross i q b b' Ω →
    ∀ w : ℝ, 0 < w → ∃ a y h, Swell (x.machine m) joint q a y h w ∧
      portion z r k i Ω q b a ≤ portion z r k (!i) Ω q b' a

def Capacity (c : ℝ) :=
  ∀ i q b b' Ω δ, z.lease i q b → z.lease (!i) q b' → z.allow i q b b' Ω δ →
    ∀ {a y h w}, Swell (x.machine m) joint q a y h w →
      rk (portion z r k i Ω q b a ⊔ portion z r k (!i) Ω q b' a) ≤ w * (c * δ)

def TestCap (c : ℝ) :=
  ∀ i q b b' Ω δ, z.lease i q b → z.lease (!i) q b' → z.allow i q b b' Ω δ →
    ∀ w : ℝ, 0 < w → ∃ a y h, Swell (x.machine m) joint q a y h w ∧
      rk (portion z r k i Ω q b a ⊔ portion z r k (!i) Ω q b' a) ≤ w * (c * δ)

structure Licence : Prop where
  paid (i h) : (salary z r k i).Renews joint (x.viewer m) (wetRoute z k U m i) h
  bare (i h) : (salary z r k i).Renews joint (x.viewer m) (dryRoute t x U m (!i)) h

structure PairTreaty (c : ℝ) : Prop extends Licence z r k where
  charges : Income z r k c
  carrier : Carrier z r k
  capacity : Capacity z r k c

end OAI.NumberTheory.Langlands.LatticeModifications.Lease
