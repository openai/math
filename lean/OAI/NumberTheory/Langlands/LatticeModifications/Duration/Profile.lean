module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.FlatAPI

/-!
# Profile test for single rectangle prefixes

`Profiles`: accuracy before and at every evaluation (strict tails at
all thresholds in the half-open interval). Through the given width,
including for all narrower prefixes in original units.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

def Accurate {X : Type*} [Lattice X] [Ranked X] [BT X] (o z : X) (W m ε : ℝ) : Prop :=
  z ≤ o ∧
  ∀ h, 0 < h → h ≤ W → ∀ u ∈ Set.Ico 0 h,
    |(displacement o (packet o z h)).real (Set.Ioi u) - m| ≤ ε * m

open EN ArithmeticIntersections Arith Filter

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] (f : Festival B T R) {p : Nat.Primes}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
  (r : Station I l y) (A : Badges) (q : Filter I)
  (W : I → ℝ) (d : I → Badge → ℝ)

def Profiles : Prop :=
  ∀ (n : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ i in q, ∀ X, r.Allows A n i X →
      let z := rectangle f r A d i X
      let m := r.quota ⊤ A i
      Accurate 0 z (W i) m ε ∧
        ∀ e, Accurate 0 ((B.prime p).sections.rep z e) (W i) m ε

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
