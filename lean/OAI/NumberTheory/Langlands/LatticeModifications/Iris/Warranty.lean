module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Marquee
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Luminous
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab

/-!
# Warranties for visibility at a site

The constants come from a dealer, chosen before the site.
The warranty asserts both kinds of visibility pulses for any pair
of white horizontal units giving the **same** pigment.
Plate formulae are the year-by-year displays on actual link
fees (Gate) and coupons (Lift).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Mandate PIT Supply Custodian

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {M : Machine I}

variable (P : Site l y)

/-- A winning request for visibility pulses. -/
structure CallSign (d : Dealer S) (b : Bid) (H J : Qty)
    (u : S.clock.Pigment → ℝ) : Prop where
  left : P.X.White H
  right : P.Y.White J
  here : P.t.sched.paint P.X (fun i => H i) = u
  there : P.t.sched.paint P.Y (fun i => J i) = u
  good : b.Good
  wins : d.wins p P.s.q.shape u P.s.w b

def gateGross (S : FieldSetup F) (u : S.clock.Pigment → ℝ) (x : ℚ) : ℝ :=
  S.clock.lenRR 0 (S.clock.bleed ((x : ℝ) • u))

variable {P} {Ω : Worth.Mask S}

/-- The two guarantees. -/
structure Honors {L : Lamps M} {h : Holders L} {b : Books h.gears}
    (d : Dealer S) (r : PIT.Station I)
    (e : Eagle P.s Ω)
    (z : Booklet h b P.s.Pair) (inn : I → UFrame I) (W : ℝ) : Prop where
  gate {b H J u} : CallSign P d b H J u →
    Marquee r {P.s.x} {P.s.y} H J (gateGross S u)
      S.clock.totalDim (S.clock.kappa 0 P.s.w) b
      (BeamTest.meter z inn W Ω) Ω
  lift {b H J u} : CallSign P d b H J u →
    ∀ {g}, P.Clear g → ∀ {C : ℚ}, b.k ≤ C →
      2*g ≤ (C:ℝ) * H P.i → g ≤ (C:ℝ) * J P.j →
      ∀ T, Luminous r {P.s.x} {P.s.y} H J
        (glow T e z inn W)
        C S.clock.totalDim (S.clock.kappa 0 P.s.w * Worth.mass Ω Ω)

/-- Warranty for a given Cab. -/
abbrev Warranty (d : Dealer S) (r : Cab M P) (e : Eagle P.s Ω) :=
  Honors (P := P) d (r.station P.F) e r.Z r.year r.W

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
