module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Satchel.Cart
public import OAI.CategoryTheory.Langlands.ReductionTensor

/-!
# Product compatibility
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic.Satchel

open CategoryTheory.Langlands
open Filter
open scoped Ac

variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LengthComplete (C i)] [∀ i, LocalCore (C i)]
variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]

/-- The two menus can pair offers in a third menu. -/
def Pairs (U : UFrame I) (X : Satchel C) (Y : Satchel C) (Z : Satchel C)
    (R : X.S → Y.S → Z.S → Prop) : Prop :=
  ∀ n m, ∃ q, ∀ᶠ i in U.f,
    ∃ f : Mor (X.c.bundle i ⊗ₒ Y.c.bundle i) (Z.c.bundle i), f.IsIso ∧
    ∀ x ∈ X.s.tier i n, ∀ y ∈ Y.s.tier i m, ∃ z ∈ Z.s.tier i q,
      R (X.s.tag i x) (Y.s.tag i y) (Z.s.tag i z) ∧
      ((gen _).map f).push ((X.c.cut i x).tensor (Y.c.cut i y)) ≤ Z.c.cut i z

end OAI.NumberTheory.Langlands.LatticeModifications.Epic.Satchel
