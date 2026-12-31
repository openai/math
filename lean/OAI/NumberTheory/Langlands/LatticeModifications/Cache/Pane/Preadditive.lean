module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Row
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Scoped Preadditive on rows, by corners. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
open CategoryTheory

variable {M : Type*} {C : Type*} {D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

variable {r s : Row M C}

local instance : Zero (r ⟶ s) where
  zero := ⟨0, 0, by simp⟩

local instance : Add (r ⟶ s) where
  add f g := ⟨f.src + g.src, f.tgt + g.tgt, fun a => by
      rw [Preadditive.comp_add, Preadditive.add_comp, f.comm, g.comm]⟩

local instance : Neg (r ⟶ s) where
  neg f := ⟨-f.src, -f.tgt, fun a => by simp [f.comm]⟩

scoped instance : Preadditive (Row M C) where
  homGroup _ _ := {
    nsmul := nsmulRec
    zsmul := zsmulRec
    zero_add f := Row.hom_ext _ _ (zero_add f.src) (zero_add f.tgt)
    add_zero f := Row.hom_ext _ _ (add_zero f.src) (add_zero f.tgt)
    add_comm f g := Row.hom_ext _ _ (add_comm f.src g.src) (add_comm f.tgt g.tgt)
    neg_add_cancel f := Row.hom_ext _ _ (neg_add_cancel f.src) (neg_add_cancel f.tgt)
    add_assoc f g h := Row.hom_ext _ _ (add_assoc f.src g.src h.src) (add_assoc f.tgt g.tgt h.tgt)
  }
  add_comp _ _ _ f g h := Row.hom_ext _ _
    (Preadditive.add_comp _ _ _ f.src g.src h.src)
    (Preadditive.add_comp _ _ _ f.tgt g.tgt h.tgt)
  comp_add _ _ _ f g h := Row.hom_ext _ _
    (Preadditive.comp_add _ _ _ f.src g.src h.src)
    (Preadditive.comp_add _ _ _ f.tgt g.tgt h.tgt)

scoped instance : (Row.srcF : Row M C ⥤ C).Additive where
  map_add {_ _ _ _} := rfl

scoped instance : (Row.tgtF : Row M C ⥤ C).Additive where
  map_add {_ _ _ _} := rfl

scoped instance (f : C ⥤ D) [f.Additive] : (Row.mapF (M := M) f).Additive where
  map_add {_ _ a b} := Row.hom_ext _ _ (f.map_add (f := a.src) (g := b.src)) (f.map_add (f := a.tgt) (g := b.tgt))

lemma row_additive (f : D ⥤ Row M C) (hs : (f ⋙ Row.srcF).Additive)
    (ht : (f ⋙ Row.tgtF).Additive) : f.Additive where
  map_add {_ _ a b} := Row.hom_ext _ _ ((f ⋙ Row.srcF).map_add (f := a) (g := b)) ((f ⋙ Row.tgtF).map_add (f := a) (g := b))

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
