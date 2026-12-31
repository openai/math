module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Reader

/-!
# Register alignment is by equality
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

variable {E : Vox R p C}

/-- Transport the sampler to its deployment (identified by equality). -/
def Sampler.deploy (σ : Sampler D l y) (h : D = E) : Sampler E l y :=
  h ▸ σ

theorem Reader.deploy {σ : Sampler D l y} (r : Reader σ) (h : D = E) :
    Reader (σ.deploy h) := by
  cases h; exact r

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
