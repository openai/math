module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Domain
public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Sampler.Count

/-!
# Station-wide reader
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open scoped Ac

open Supply Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {I : Type} [GenericKit.{0}]
  {p : Nat.Primes} {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {l : S.Scope p} {y : ℕ → S.QuakeShape}

open PressureRoots

/-- Reader through poses and anchors.

This is an authorization predicate, not specifying how to make
the sampler or certifying its arithmetic origin. -/
structure Reader (σ : Sampler D l y) : Prop where
  valid : σ.Valid
  counted : σ.Counted
  stable {I : Type} {U : UFrame I} {r : Station I l y} {A : Badges} :
    r.Valid U A →
    ∀ᶠ i in U.f, ∀ x u, Reframe x u → r.cut D ⊤ A i x = r.cut D ⊤ A i u
  anchors {I : Type} {U : UFrame I} {r : Station I l y} {A : Badges} :
    r.Valid U A → ∀ b, Reanchors b r A U.f

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
