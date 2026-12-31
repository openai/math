module

public import OAI.NumberTheory.Langlands.LatticeModifications.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
public import OAI.NumberTheory.Langlands.Mask.Tiny

/-!
# Price test

For contact in a Wheel era (era year indices i : I; Wheel year
evaluated on coupon pins from a booklet Z).

This is a *criterion*, used for sale/reliable yearly calendars
in outer frames. "Frame" prices are expressed here equivariantly:
gain divided by local mask area tends to height change times
price, for late apertures near an eligible width. Buyer words are
Wheel buyer families (single address or ordinary-marked), even
allowed to vary with the outer frame.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open FieldSetup FieldSetup.Scope Filter
open PIT Supply Custodian
open scoped _root_.Topology Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {s : Spire l} {Ω : Worth.Mask S}

variable {I : Type} {M : Machine I} {lamp : Lamps M} {h : Holders lamp} {b : Books h.gears}


section
variable (r : PIT.Station I) (A : I → Tokens)

/-- Width observed through Wheel. -/
def obs := r.temper (fun i => (A i).width)

/-- Era pricing at an eligible buyer not necessarily marked. -/
abbrev Buyer := Period.Steady r A

/-- A single address. -/
def Cell : Prop :=
  ∀ᶠ i in r.U.f, ∃ a, ∀ x ∈ A i, x.addr = a

/-- Buyer sovereignty for Wheel. -/
def Noble : Prop :=
  (∃ x m, OrdMark r x A m) ∨ (Buyer r A ∧ Cell r A)

end

/-- Frame-invariant price criterion for Wheel. -/
def PriceTest (r : PIT.Station I) (D : Deck r.U) (e : Eagle s Ω)
    (paint : ((r.F → ℝ) × ℝ) →ₗ[ℝ] S.clock.PeakWidth) (Z : Booklet h b s.Pair) : Prop :=
  ∀ {T : Type} (V : UFrame T) (n : T → ℕ) (a : T → Worth.Mask S)
      (j : T → ℝ) (J : ℝ) (A : T → I → Tokens) (u : r.F → ℝ),
    Tendsto n V.f atTop → Tendsto a V.f (Mask.lit (Worth.mass Ω) (Mask.bits Ω)) →
    Tendsto j V.f (𝓝 J) → 0 < J →
    (∀ᶠ t in V.f, Noble r (A t)) → Tendsto (fun t => obs r (A t)) V.f (𝓝 u) →
    e.O.wide (paint (u,J)) →
    ∀ f, e.O.Valid f → ∀ w : ℝ, 0 < w →
      Tendsto (fun z : T × I =>
          let rcp := Z.wallet (D.epoch.inn z.2) (A z.1 z.2).pay
          let pay := e.coupon (n z.1) (a z.1) (j z.1)
          rcp.gain (pay f) (pay (Pillar.addC f w)) / Worth.mass Ω (a z.1))
        (V.prod r.U).f (𝓝 (w * e.O.gross (paint (u,J))))

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
