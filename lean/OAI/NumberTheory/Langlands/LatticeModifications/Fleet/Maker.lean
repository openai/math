module

public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Counter
public import OAI.NumberTheory.Langlands.LatticeModifications.License

/-!
# Box law for fleets

At a station and viewport, a member vocalist per index.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

set_option autoImplicit false

universe u
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  [Serre.Available.{u}]

def Fleet.Issues {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    (f : Fleet R p) (l : S.Scope p) (tent : BoxTent S) (T : Crystal.Tuning) : Prop :=
  ∀ {I : Type u} {y : ℕ → S.QuakeShape} (r : Station I l y)
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  (q : ∀ i, Vocalist R p (C i)) {U : UFrame I} [U.CI] (v : Viewport U),
  (∀ i, f.Member (q i)) → v.Thick → ∀ P : Reserve,
    (r.counter q (f.gears S.chassis) P v).License P tent T

/-- Availability law, for given tuning. There will be a universal tuning. -/
def Fleet.BoxLaw (f : Fleet R p) (T : Crystal.Tuning) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F} (l : S.Scope p),
    ∃ tent : BoxTent S, Fleet.Issues.{u} f l tent T

end OAI.NumberTheory.Langlands.LatticeModifications
