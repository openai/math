module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellDefs
public import OAI.NumberTheory.Transcendence.Eff.ModuleDefs
public import OAI.NumberTheory.Transcendence.Eff.Basic
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Tensor

/-!
# Free abelian groups, effectively

The specification covers free abelian groups on small types, in particular
`ZArrow`s between schemes.

We use the representation via `toFinsupp`: present an element with repetitions
allowed and no decision of equality of generators required.
-/

@[expose] public noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Transcendence.Effective
open FreeAbelianGroup

local macro "TYPES " xs:ident+ ", " t:term : term => do
  xs.foldrM (init := t) fun x t => `(ALL ($x:ident : Type) [ERep $x], $t)

/-- Effective operations on the free abelian group on any represented type.
`mapGen` is a manual rule: a map out of the group can be computed if one can
compute the values on generators (and target operations). -/
class FreeAbAPI : Prop where
  ops : Can (TYPES α, addGroupOps (FreeAbelianGroup α))
  generator : Can (TYPES α, INPUT x : α, getE (of x))
  mapGen : Can (TYPES α M, ALL [AddCommGroup M] (f : FreeAbelianGroup α →+ M),
    addGroupOps M ⟶ₑ (INPUT x, getE (f (of x))) ⟶ₑ getE f)
  enum : Can (TYPES α, enumerate α ⟶ₑ enumerate (FreeAbelianGroup α))
  eq : Can (TYPES α, semiEqE α ⟶ₑ semiEqE (FreeAbelianGroup α))
  dec : Can (TYPES α, decEqE α ⟶ₑ decEqE (FreeAbelianGroup α))
  coeff : Can (TYPES α, decEqE α ⟶ₑ INPUT x : α, getE (coeff x))
  support : Can (TYPES α, decEqE α ⟶ₑ INPUT x : FreeAbelianGroup α, getE x.support)

attribute [effect] FreeAbAPI.ops FreeAbAPI.generator FreeAbAPI.enum
  FreeAbAPI.eq FreeAbAPI.dec FreeAbAPI.coeff FreeAbAPI.support

namespace FreeAbEff

@[effect] lemma finsupp :
    Can (TYPES α, getE (toFinsupp (X := α))) := by
  eff_intro _ _ (x, h)
  eff_apply h

@[effect] lemma finsupp_inv :
    Can (TYPES α, getE (Finsupp.toFreeAbelianGroup (X := α))) := by
  eff_intro _ _ (x, h)
  eff_change getE (toFinsupp (Finsupp.toFreeAbelianGroup x))
  rw [toFinsupp_toFreeAbelianGroup]
  eff

-- A local application rule; use the module library in downstream proofs.
lemma addHom :
    Can (TYPES α β, ALL [AddZeroClass α] [AddZeroClass β],
      INPUT f : α →+ β, getE ⇑f) := by
  eff_intro _ _ _ _ _ _ (f, h)
  eff_apply h

variable [FreeAbAPI]

@[effect] lemma free_map :
    Can (TYPES α β, INPUT f : α → β, getE (map f)) := by
  eff_intro α _ β _ f
  eff_apply FreeAbAPI.mapGen
  · eff
  · eff_intro x
    rw [map_of_apply]
    eff

@[effect] lemma free_lift :
    Can (TYPES α M, ALL [AddCommGroup M], addGroupOps M ⟶ₑ
      INPUT f : α → M, getE (lift f)) := by
  eff_intro α _ M _ _ _ f
  eff_apply FreeAbAPI.mapGen
  · eff
  · eff_intro x
    rw [lift_apply_of]
    eff

/-- To compute a biadditive map it's enough to compute images of generator pairs. -/
lemma bimap :
    Can (TYPES α β M,
      ALL [AddCommGroup M] (f : FreeAbelianGroup α →+ FreeAbelianGroup β →+ M),
        addGroupOps M ⟶ₑ
        (INPUT x y, getE (f (of x) (of y))) ⟶ₑ
        INPUT a b, getE (f a b)) := by
  eff_intro α _ β _ M _ _ f _ _ a b
  eff_have left : (INPUT x, getE (f (of x)))
  · eff_intro x
    eff_apply FreeAbAPI.mapGen <;> eff
  eff_change getE (f.flip b a)
  eff_have : getE (f.flip b)
  · eff_apply FreeAbAPI.mapGen
    · eff
    · eff_intro x
      eff_change getE (f (of x) b)
      eff [addHom]
  eff [addHom]

@[effect] lemma mapZ :
    Can (ALL (C : Type*) [Category.{0} C] (D : Type*) [Category.{0} D]
        (F : C ⥤ D) (X Y : C) [ERep (X ⟶ Y)] [ERep (F.obj X ⟶ F.obj Y)],
      (INPUT f : X ⟶ Y, getE (F.map f)) ⟶ₑ
      INPUT f : X ⟶ℤ Y, getE (ZArrow.mapZ F f)) := by
  unfold ZArrow.mapZ ZArrow.mapZAdd
  eff [addHom]

@[effect] lemma comp :
    Can (ALL (C : Type*) [Category.{0} C] (X Y Z : C)
        [ERep (X ⟶ Y)] [ERep (Y ⟶ Z)] [ERep (X ⟶ Z)],
      (INPUT (f : X ⟶ Y) (g : Y ⟶ Z), getE (f ≫ g)) ⟶ₑ
      INPUT (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z), getE (ZArrow.comp f g)) := by
  eff_intro _ _ _ _ _ _ _ _ _
  unfold ZArrow.comp
  eff_apply bimap
  · eff
  · eff_intro x y
    eff_change getE (ZArrow.comp (of x) (of y))
    rw [ZArrow.of_comp_of]
    eff

@[effect] lemma tensor :
    Can (ALL (C : Type*) [Category.{0} C] (D : Type*) [Category.{0} D]
        (E : Type*) [Category.{0} E] (F : C × D ⥤ E)
        (X X' : C) (Y Y' : D)
        [ERep (X ⟶ X')] [ERep (Y ⟶ Y')] [ERep (F.obj (X, Y) ⟶ F.obj (X', Y'))],
      (INPUT (f : X ⟶ X') (g : Y ⟶ Y'), getE (F.map ((f,g) : (X,Y) ⟶ (X',Y')))) ⟶ₑ
      INPUT (f : X ⟶ℤ X') (g : Y ⟶ℤ Y'), getE (ZArrow.tensorZ F f g)) := by
  eff_intro _ _ _ _ _ _ F _ _ _ _ _ _ _ _
  unfold ZArrow.tensorZ
  eff_apply bimap
  · eff
  · eff_intro x y
    eff_change getE (ZArrow.tensorZ F (of x) (of y))
    simp
    eff

end FreeAbEff
end OAI.NumberTheory.Transcendence.Effective
