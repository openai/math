module

public import OAI.NumberTheory.Langlands.LatticeModifications.Podium.Shine
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Salary

/-!
# Ignition by arbitrarily close twins

Criterion: we can use clipping even without calibrating VP (vertical)
pay as an integral of our own colength forecasts. Instead, at arbitrarily
small yaw staggering, we have a twin with full calibration, the same vertical
fees, and comparison of raw wage plates at any requested finite set of widths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Podium

open scoped Ac
open Supply PIT Emission Filter
open scoped _root_.Topology

open KH _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  [Serre.Available.{0}]

def Twinning (D : Daylight S) (H' : Legend.Patch l) {h : m.Warranty s l H}
    {I : Type} {U : UFrame I} {y} (v : Stay h.plate U y)
    (j : ℕ) (R : Province l)
    (r : I → Ribbon m.outpost S) (n : ℕ) (a : ℚ) (fare : Qty → ℚ → ℝ) :=
  ∀ (X : Finset Qty) (δ : ℚ), 0 < δ →
    ∃ (site twin : Site R) (r' : I → Ribbon m.outpost S),
      site.fare v.g v.t = fare ∧ site.e = twin.e ∧
      Salary v j site r n a ∧ Canton D H' v j twin r' n a ∧
      ∀ {d : ℝ}, 0 < d → ∀ x ∈ X, ∀ {z}, XP.Live v.g a x z → XP.Live v.g a x (z+δ) →
        OrdLE (v.test n n) x
          ((v.award r').plate (v.lamps fun _ => d) (z+δ))
          ((v.award r).plate (v.lamps fun _ => d) z)

def Escort (D : Daylight S) (H' : Legend.Patch l) (h : m.Warranty s l H) :=
  ∀ {I : Type} {U : UFrame I} {y} {v : Stay h.plate U y}
      {j R r n a fare W},
    Twinning D H' v j R r n a fare → (∀ᶠ i in U.f, 1 ≤ W i) →
    Shine n (h.narrow W r) U v.g a v.r S.clock.totalDim fare

end OAI.NumberTheory.Langlands.LatticeModifications.Podium
