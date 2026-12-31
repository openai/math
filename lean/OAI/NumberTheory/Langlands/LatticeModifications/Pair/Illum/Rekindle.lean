module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Future
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Ignited

/-!
# Explicit probes of deformation type

Cost authentication for fixed component directions. Here we take a
repetition (`O.Acc`), with beckoning directions, over a complete price.
Using local calibration we qualify each direction as an actual scaled
difference of fast probes.

We work at camera level to separate questions of existence and coverage
of grids and lenses (which can depend on e.g. the price). One uses this with
an **acceleration** at that camera, checking its base price charge
beckons; `Duo` captures just the part of the witness pertaining to the
deformation and pullback of charges.

This is not needed for the proof of exchange over our extended pairing
domain, which works with a more permissive kind of witness even without
completeness.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG Calibration Emission Supply PIT
variable [Serre.Available.{0}] [Db.Law]

section

variable {I : Type} {U : UFrame I} {f : Starlight} {F : Face} {m : f.records I}
    {O : Objective (f.years I) U F m} {g : Focus O} {e : Spool f U}
    (d : O.Acc) (k : Camera e g) (P : Price O.C)

def Kindled (χ : O.C → ℝ) : Prop :=
  ∃ ψ, (∀ i, IgnitedPlus (k.showpiece.action.restrict (U.rankedDiagT f.H)) P (ψ i)) ∧
    Beckons d ψ χ

def Duo (χ : O.C → ℝ) (B : ℝ) : Prop :=
  ∃ p q, Kindled d k P p ∧ Kindled d k P q ∧ χ = B • (p - q)

end

class Rekindle : Prop where
  duo {I : Type} {U : UFrame I} {f : Starlight} {F : Face} {m : f.records I}
    {O : Objective (f.years I) U F m} {g : Focus O} {e : Spool f U}
    {d : O.Acc} (k : Camera e g)
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N] [AllLengths N]
    {j : TFun N f.H} {z} {ψ : I → O.C → ℂ} {χ : O.C → ℂ} {L : ℝ} :
    Lively g → Greeting j → j.HC →
    z ∈ O.L.tube →
    let P := O.venue.P.price z
    P.Complete → Beckons d (fun _ => P.Z) P.Z →
    (∀ i, Admits (k.invite j) P (ψ i)) → 0 < L → (∀ i X, ‖ψ i X‖ ≤ L * P.mass X) →
    Beckons d ψ χ →
    Duo d k P (fun X => (χ X).re) (100 * L) ∧ Duo d k P (fun X => (χ X).im) (100 * L)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
