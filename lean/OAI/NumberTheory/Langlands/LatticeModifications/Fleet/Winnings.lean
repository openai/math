module

public import OAI.NumberTheory.Langlands.LatticeModifications.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Bank.Layout
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Dab

/-!
# Fixed-budget winning arrays, scalar witnesses

Export for Actual users of recession-cut saturation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter
open PressureRoots

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

def Fleet.Winnings (f : Fleet R p) (l : S.Scope p) (ok : l.Quake → Prop) : Prop :=
  ∀ {y} {I : Type} {U : UFrame I} [U.CI] (r : Station I l y) {A},
    r.Valid U A → (∀ z ∈ A.slots, ok (r.v0.quake z)) →
    ∀ c > 0, ∀ ε > 0, ∃ a ∈ rolls U
        (fun i => r.mass A i * (r.s i).weight A)
        (r.unit (f.gears S.chassis) A)
        (Bank.double.tier r A),
      ∀ᶠ i in U.f, ∀ d ≥ c, ∀ e : f.Single,
        r.s0.wage r.x ⊤ A - ε ≤
          (r.capsule (fun _ => e.D) (f.gears S.chassis) ⊤ A).rate a i d

end OAI.NumberTheory.Langlands.LatticeModifications
