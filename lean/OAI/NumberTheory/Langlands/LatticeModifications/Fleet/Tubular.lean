module

public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Tip
public import OAI.NumberTheory.Langlands.LatticeModifications.Rect

/-! # Tube rules on actual rounds -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fleet

open Filter
variable [GenericKit.{0}] [Serre.Available.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

def Tubular (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ {I : Type} {U : UFrame I} [U.CI] {y} (r : Station I l y)
    (T : f.Round I) {A} {v : Viewport U},
    r.Valid U A → (∃ b > 0, ∀ᶠ i in U.f, b ≤ v.width i) →
    ∀ (z : A.slots) {w}, Neutral l.perm ((y z).profile false).word →
    (y z).Ordinary → S.clock.Native p ((y z).order false) w →
    ∀ hc, Anchor.Tip (T.cap r A) hc v z w

end OAI.NumberTheory.Langlands.LatticeModifications.Fleet
