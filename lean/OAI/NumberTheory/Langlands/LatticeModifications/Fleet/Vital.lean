module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hot
public import OAI.NumberTheory.Langlands.LatticeModifications.WageShelfLaw

/-!
# Fleet vitality

Activation power on ordinary station currencies.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open scoped Ac
open Filter _root_.Topology

universe u
variable [GenericKit.{0}] [Serre.Available.{u}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

def Fleet.Vital (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ {I : Type u} {U : UFrame I} [U.CI] {y} (r : Station I l y)
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)] [∀ i, LocalCore (C i)]
    [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    (D : ∀ i, Vox R p (C i)) (_ : ∀ i, f.has (D i)) (v : Viewport U) (P) {A}
    (_ : r.Valid U A) (hc),
    let E := (r.capsule D (f.gears S.chassis) P A).dialTone hc v
    (Tendsto v.width U.f (𝓝 1) → r.Hot U A P v E) ∧
    (Tendsto v.width U.f atTop → r.Uncapped U A P v E)

end OAI.NumberTheory.Langlands.LatticeModifications
