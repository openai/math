module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
public import OAI.NumberTheory.Langlands.MapWire

/-!
# Shifts of realization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope

open scoped Ac

variable {C : Ac.{0}} [Tensor C]

/-- Embedding from one scope to another. -/
structure Shift (S T : Scope C) where
  e : S.sys.Emb T.sys

namespace Shift

variable {S T V : Scope C} (h : S.Shift T) {X Y Z : C}

def id (S : Scope C) : S.Shift S := ⟨.id _⟩
def seq (k : T.Shift V) : S.Shift V := ⟨k.e.comp h.e⟩

/-- Effect on cuts. -/
abbrev cut (p : S.Cut X) : T.Cut X := h.e p

abbrev hom : S.F.toAF.pp.Hom T.F.toAF.pp := h.e.toHom

/-- Effect on arrows. -/
def arr (f : S.A X Y) : T.A X Y := h.hom.mapWire (S.val f)

theorem graph (f : S.A X Y) :
    h.cut (S.graph f) = T.graph (h.arr f) :=
  h.hom.wireSb_graph (S.val f)

theorem arr_map (f : Mor X Y) :
    h.arr (S.i.map f) = T.i.map f :=
  h.hom.mapWire_map f

theorem arr_add (f g : S.A X Y) :
    h.arr (f + g) = h.arr f + h.arr g :=
  h.hom.mapWire_add (S.val f) (S.val g)

theorem arr_aid (X : C) :
    h.arr (aid (S.i X)) = aid (T.i X) :=
  h.hom.mapWire_aid X

theorem arr_seq (f : S.A X Y) (g : S.A Y Z) :
    h.arr (f ≫ₐ g) = h.arr f ≫ₐ h.arr g :=
  h.hom.mapWire_seq (S.val f) (S.val g)

@[implicit_reducible]
def functor : AF S.cat T.cat where
  obj X := X
  map := h.arr
  map_add := h.arr_add
  map_seq := h.arr_seq
  map_aid := h.arr_aid

theorem arr_sub (f g : S.A X Y) :
    h.arr (f - g) = h.arr f - h.arr g :=
  h.functor.map_sub ..

theorem arr_zero (X Y) :
    h.arr (0 : S.A X Y) = 0 :=
  h.functor.map_zero ..

theorem push (f : S.A X Y) (p) :
    h.cut (S.push f p) = T.push (h.arr f) (h.cut p) :=
  h.hom.wireSb_push (S.val f) p

theorem pull (f : S.A X Y) (p) :
    h.cut (S.pull f p) = T.pull (h.arr f) (h.cut p) :=
  h.hom.wireSb_pull (S.val f) p

end Shift

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
