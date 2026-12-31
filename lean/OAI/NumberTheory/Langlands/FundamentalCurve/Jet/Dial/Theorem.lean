module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rd
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.ArrayJet

/-!
# Jets on stable subquotients (`fc:M:stable`)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

namespace Roster

variable (r : Roster P L G ι) (B : Box L)

structure Fees (p : Nat.Primes) (u w) (i : (r.S B u).Cut → ℝ) : Prop where
  continuous : Continuous i
  increment {A} : (r.S B u).Rational A →
    (r.S B w).Rational ((r.radial B p u w).push A) ∧
    i A = (r.S B w).rd ((r.radial B p u w).push A) - (r.S B u).rd A
  stable {U} : r.Stable B U → (r.S B u).Visible (U u) →
    i (U u) = (w - u) * r.M B u (U u)

section

variable (w : ℝ) (C : R.Bundle) (Y : C.Cut)

local notation "S₀" => r.S B w
local notation "T" => C.tensor (r.S B w)
local notation "col" => AF.sub (tLeft C.gen)
local notation "J" => r.arrayJet B w C Y

/-- Projection statement in lift convention. The projected jet
is represented by its inverse image in the original wire. Rank, degree on
the quotient are the differences from cylinder base; the last field
identifies saturating this projection with projecting the saturation
(surjectivity onto saturation). -/
structure Projection (A : (S₀).Cut) : Prop where
  base : (T).Rational (col A)
  rational : (T).Rational (J ⊔ col A)
  rank : rk (J ⊔ col A) - rk (col A) = rk Y * ((S₀).rank - rk A)
  degree : (T).rd (J ⊔ col A) - (T).rd (col A) =
    rk Y * ((S₀).deg - (S₀).rd A) + C.rd Y * (r.M B w ⊤ - r.M B w A)
  sat : (T).sat (J ⊔ col A) = (T).sat J ⊔ (T).sat (col A)

/-- Main formulas at width `w` for a visible stable cut and a code. -/
structure StableResult (A : (S₀).Cut) : Prop where
  jet : (T).Rational J
  rank : rk (J ⊓ col A) = rk Y * rk A
  degree : (T).d (J ⊓ col A) =
    (rk Y : EReal) * (S₀).d A + C.d Y * (r.M B w A : EReal)
  projection : (S₀).Rational A → r.Projection B w C Y A

end

/-- Results for the slot array on box B. -/
structure Results : Prop where
  radial {p u w} : p ∈ r.motion.retained → u ≤ w → (r.radial B p u w).IsIso
  mask (w) {E} : MeasurableSet E →
    r.mask B w E ⊓ r.mask B w Eᶜ = ⊥ ∧ r.mask B w E ⊔ r.mask B w Eᶜ = ⊤
  inter (w) {E F} : MeasurableSet E → MeasurableSet F →
    r.mask B w (E ∩ F) = r.mask B w E ⊓ r.mask B w F
  rank (w) {E} (h : MeasurableSet E) :
    rk (r.mask B w E) =
      (∑ i, (r.coeff i).rank * (r.tape i).mult) * (B.profile.restrict h).mass
  meterTop (w) : r.Metered B w ⊤
  metered {w A} : r.Splits B w A → r.Metered B w A
  dial {U} : r.Stable B U → ∀ u w, r.dial B u (U u) = r.dial B w (U w)
  fees {p u w} : p ∈ r.motion.retained → u ≤ w → ∃ i, r.Fees B p u w i
  stable {U} : r.Stable B U → ∀ w, (r.S B w).Visible (U w) →
    ∀ {C Y}, r.motion.sample.Code C Y → r.StableResult B w C Y (U w)

end Roster

/-- Paper 2, jets on a stable subquotient; no EC hypothesis. -/
def StableTheorem : Prop :=
  ∀ {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G]
    {ι : Type} [Fintype ι] {r : Roster P L G ι},
    r.Ready → ∀ B, r.Results B

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
