module
public import OAI.NumberTheory.Langlands.DG.DGPlay
public import OAI.NumberTheory.Langlands.DG.DMapH

/-! Gears for moving cameras -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


variable {A B C : DGCat.{0}}

structure Gear (A B : DGCat.{0}) where
  enh : Enh A B
  h : A.Obj ⥤ B.Obj
  agrees : enh.h = h

namespace Gear

@[implicit_reducible]
def seq (f : Gear A B) (g : Gear B C) : Gear A C where
  enh := g.enh.comp f.enh
  h := f.h ⋙ g.h
  agrees := by rw [DGCat.Obj.comp_h,f.agrees,g.agrees]

@[implicit_reducible]
def ofMap (f : A ⟶ B) : Gear A B := ⟨f.rep, f.h, rfl⟩

@[implicit_reducible]
def ofStrict (f : Strict A B) : Gear A B := ⟨f.enh, f.h, f.enh_h⟩

abbrev code (f : Gear A B) : A ⟶ B := DMap.mk f.enh

instance (f : Gear A B) : f.h.Additive := by rw [← f.agrees]; infer_instance

abbrev ac [Stable A] [Stable B] (f : Gear A B) := acFunctor f.h

/-- An iso on h lifts to an enhanced iso. -/
def Gel (f g : Gear A B) (i : f.h ≅ g.h) : Prop :=
  ∃ j : f.enh ≅ g.enh,
    eqToIso f.agrees.symm ≪≫ isoH j ≪≫ eqToIso g.agrees = i

end Gear


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
