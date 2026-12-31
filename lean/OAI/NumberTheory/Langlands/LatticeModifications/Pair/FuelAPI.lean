module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Wick
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Thrift
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Doorway

/-!
# Arbitrary eligible charges, from faster comparisons

`FuelAPI`: Charges obtained by an exact faster comparison (`UsesFuel`)
power pairing programs, with an absolute cost estimate.

Thus if a complex charge has, at every sufficiently large dyadic scale,
such a qualification on *some* grid, and with stipulated cost decay,
then

* it is lit at this hall (thus eligible for gallery reading),
* it has bounds (`Thrift`) on all scales and all tube shapes.

So e.g. the qualification on a chosen ray suffices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open _root_.Filter Calibration

variable {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
universe u
local notation "S" => ULPlan.cat (U.ranked (fun _ => H))
local notation "bank" => stepBank U (fun _ => H)

/-- Dyadic-scale eligibility. Prices need only stay in a dilating compact
set (e.g., on one ray as in the manuscript `pair:scales`). -/
def Fueled (x : Hall.{u} S) {ι : Type} {L : Lab ι} (P : L.Chart x.cat)
    (m : ℕ) (ψ : x.cat → ℂ) : Prop :=
  ∃ K, IsCompact K ∧ ∃ B : ℝ, 0 < B ∧
    ∀ᶠ n : ℕ in atTop, ∃ w ∈ K, (2^n : ℝ) • w ∈ L.tube ∧
      ∃ g : Booth x.batch, g.Good ∧ g.price = P.price ((2^n : ℝ) • w) ∧
        UsesFuel g.station (fun X => (ψ X).re) (B / (2^n)^m) ∧
        UsesFuel g.station (fun X => (ψ X).im) (B / (2^n)^m)

variable (U H)

/-- Two consequences. The manuscript application uses the dyadic one. -/
structure FuelAPI : Prop where
  quotes {b : Base S} {s : Format} {x : Station b s} {χ : b.cat → ℝ} {L : ℝ} :
    0 < L → UsesFuel x χ L →
      Quotes bank x χ (100 * L)

  dyadic {x : Hall.{u} S} {ι : Type} {L : Lab ι} {P : L.Chart x.cat} {m k : ℕ}
      {ψ : x.cat → ℂ} :
    P.Bench k → Fueled x P m ψ →
      Deal.Lit bank x ψ ∧ Thrift P m (fun X => (ψ X).re) ∧ Thrift P m (fun X => (ψ X).im)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
