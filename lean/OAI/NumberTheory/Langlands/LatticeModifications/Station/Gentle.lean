module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tier
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusCapsule
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Nest
public import OAI.CategoryTheory.Langlands.Reduction

/-!
# Finite-width contact

The requested depth multiplier and archimedean tolerance must
depend (besides station and parameters) on the lens, but no finer
year data.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter _root_.Topology Tags.String
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Station

open CategoryTheory.Langlands

variable {I : Type*} [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]

def Gentle (r : Station I l y) (U : UFrame I) (A : Badges)
    (c : Capsule C (r.poses A)) : Prop :=
  ∀ (n : ℕ) (δ : ℝ), 0 < δ →
  ∃ (κ : MicroLens → ℝ) (W : MicroLens → Set (Offset S.n F)),
    (∀ m, W m ∈ 𝓝 1) ∧ ∀ᶠ i in U.f, ∀ H ≥ (1 : ℝ),
    ∀ a b : r.poses A i, r.Allows A n i a → r.Allows A n i b →
    ∀ w : l.Window, (∀ j : A.slots, (b.pair j).label = l.view (a.pair j).label w) →
    (∀ j : A.slots, ∀ s, Synch (κ (r.lens i) * H) ((a.pair j).string s)
      (((r.v i).quake j).shift w.2.1 ((b.pair j).string s))) →
    (∀ f ∈ A, (a.offset f)⁻¹ * w.1 * b.offset f ∈ W (r.lens i)) →
    gap (genRed H (c.cut i a)) (genRed H (c.cut i b)) ≤ δ * c.mass i * H

end Station
end OAI.NumberTheory.Langlands.LatticeModifications
