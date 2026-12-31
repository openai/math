module

public import OAI.NumberTheory.Langlands.LatticeModifications.WageShelfLaw

/-!
# Co-final large-width pressure upper bound on unmoored unary stations
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open Filter

variable [GenericKit.{0}] [Serre.Available.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

def Fleet.SailWide (f : Fleet R p) (l : S.Scope p) (ok : l.Quake → Prop) : Prop :=
  ∀ {I : Type} {U : UFrame I} [U.CI] {y} (r : Station I l y)
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)] [∀ i, LocalCore (C i)]
    [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    (D : ∀ i, Vox R p (C i)) {A},
    (∀ i, f.has (D i)) →
    r.Valid U A → (∀ z ∈ A.slots, ok (r.v0.quake z)) → A.slots.card = 1 →
    ∀ hv (g : I → ℝ), ∃ v : Viewport U,
      (∀ᶠ i in U.f, g i ≤ v.width i) ∧
      ∃ z, ((r.capsule D (f.gears S.chassis) ⊤ A).dialTone hv v).Covers z
        (r.Abroad U A) (fun _ => 1) ∧ rk z ≤ r.s0.wage r.x ⊤ A

end OAI.NumberTheory.Langlands.LatticeModifications
