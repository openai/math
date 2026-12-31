module

public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Terminal
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesStudio

/-!
# Slow contact request
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands


set_option autoImplicit false

universe u

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {I : Type u}

def SlowContact (U : UFrame I)
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    (D : ∀ i, Vox R p (C i)) (l : S.Scope p) : Prop :=
  ∀ {y : ℕ → S.QuakeShape} (r : Station I l y) (A : Badges) (k : ℕ) (f b : Badge),
    A.slots = {k} → r.Valid U A → r.Fast U A k f →
    b ∈ A → b ≠ f → ∀ q P g,
    let x := r.capsule D q P {b}
    r.Terminal U {b} k f g x x.cut

def Fleet.SlowService (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ {I : Type u} (U : UFrame I) [U.CI]
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    [∀ i, Subsingleton (Eval (C i))]
    (D : ∀ i, Vox R p (C i)), (∀ i, f.has (D i)) → SlowContact U D l

end OAI.NumberTheory.Langlands.LatticeModifications
