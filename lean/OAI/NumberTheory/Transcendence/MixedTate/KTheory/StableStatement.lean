module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableTelescope
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.CoreAdditive
public import Mathlib.CategoryTheory.Retract

/-!
# Stable homology statement

A criterion identifying the stable telescope with the additive quotient of core homology.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable

/-- Realize a block system as automorphism groups of a dyadic family of objects
in `C` which is cofinal up to retracts. -/
structure AutData (B : Blocks.{0}) (C : Type) [SmallCategory C] [Preadditive C] where
  X : ℕ → C
  iso (r : ℕ) : B.G r ≃* Aut (X r)
  b (r : ℕ) : BiprodData (X r) (X r) (X (r+1))
  iso_block {r : ℕ} (x y : B.G r) :
    iso (r+1) (B.block r (x, y)) = (b r).mapIso (b r) (iso r x) (iso r y)
  cofinal (Y : C) : ∃ r, Nonempty (Retract Y (X r))

namespace AutData

variable {B : Blocks.{0}} {C : Type} [SmallCategory C] [Preadditive C]
  (A : AutData B C)

@[implicit_reducible]
def act (r : ℕ) : SingleObj (B.G r) ⥤ C where
  obj _ := A.X r
  map x := (A.iso r x).hom
  map_id _ := by rw [SingleObj.id_as_one, map_one]; rfl
  map_comp _ _ := by rw [SingleObj.comp_as_mul, map_mul]; rfl

end AutData

/-- Any map implementing the comparison between positive homology of the stable telescope
and the additive quotient must be an isomorphism. -/
def StableIso : Prop :=
  ∀ {B : Blocks.{0}} {C : Type} [SmallCategory C] [Preadditive C] [HasBinaryBiproducts C]
    (A : AutData B C) {i : ℤ}, i < 0 →
    ∀ {V : Type} [AddCommGroup V] [Module ℚ V]
      (f : (SC.bar (Core C)).H i →+ V), IsUniversal f →
    ∀ (m : B.Tel.H i →+ V),
      (∀ r x, m ((Cx.tel.ι B.step r).H i x) =
        f ((SC.barMap (Core.functorToCore (A.act r))).H i x)) →
      Function.Bijective m

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable
