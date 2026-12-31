module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Base
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Daybreak
public import OAI.NumberTheory.Langlands.LatticeModifications.Legend

/-!
# Cab: projection of an actual payment year behind a peak request

`Cab M P` stores the economically relevant data we extract from a year of
actual shooting on site `P`, **before** any choice of pricing chamber.
In particular, raw unary-slot and pair-site year booklets are fixed.
E.g., the screen price determined by a literal pair-site fee (not a mask)
can be stated on the cab.

It is useful to go through this projection (rather than always carrying
the physical year parameters) to control dependencies, including in
vertices of mobility comparisons. This file is just syntax. The actual
projection needs the shooting and unary-photo interfaces. No economic
claims are implied about an arbitrary cab.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open PIT Supply Custodian

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

variable {I : Type} {M : Machine I}

/-- Calendar cab: projection of economic data at one site. -/
structure Cab (M : Machine I) (P : Site l y) where
  U : UFrame I
  kit : I → Kit
  scale : I → Scale
  D : Deck U
  c : I → Vacuum.RateCard
  W : ℝ
  bare : Viewer M
  paid : Viewer M
  h : Holders paid.lamp
  lit (i) : (paid.lamp i).Lit
  sun : ℝ → Sun M
  b : Books h.gears
  uni (R : Province l) : Bool → Booklet h b R.O.S
  raw : Bool → Booklet h b P.s.q.Pair
  Z : Booklet h b (P.s.q.Pair × P.s.q.Pair)



namespace Cab

variable {P : Site l y} (r : Cab M P)

abbrev lamp := r.paid.lamp
abbrev year (i : I) : UFrame I := r.D.epoch.inn i

/-- Canonical (bare-knob) station. -/
@[instance_reducible]
def station (G : Face) : PIT.Station I where
  U := r.U
  K := r.kit
  s := r.scale
  F := G
  batch := 5
  starts i := (r.kit i).Struck G 3
  trim := RoleSpare r.U

/-- Euclidean unary calendar, for either slot. -/
@[instance_reducible]
def period (R : Province l) (d : Bool) :
    Period (r.station (P.side d)) r.h R.O where
  lit := r.lit
  D := r.D
  b := r.b
  W := r.W
  c := r.c
  booklet := r.uni R d
  paint := (R.legend y (if d then P.s.y else P.s.x)).paint P.t (P.side d)

/-- Tags at raw pair-site prices. -/
def tag (a : (P.s.q.Pair × P.s.q.Pair) → ℝ) : r.h.Panel :=
  r.Z.pin r.year fun _ => a

/-- Displayed plate at raw pair-site prices. -/
def screen (a : (P.s.q.Pair × P.s.q.Pair) → ℝ) : PIT.Plate r.lamp :=
  (r.tag a).screen

end Cab
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
