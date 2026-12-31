module

public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict

/-!
# Strict agreement of maps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open CategoryTheory AG

namespace Lamp

variable {k : Type} [CommRing k]
  {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}
  {f g h : X ⟶ Y}

structure Together (u : GD.Map G H f) (v : GD.Map G H g) : Prop where
  obj : f = g
  arr : u.arr = v.arr

namespace Together

variable {u : GD.Map G H f} {v : GD.Map G H g} {w : GD.Map G H h}

lemma refl (u : GD.Map G H f) : Together u u := ⟨rfl,rfl⟩

lemma trans (a : Together u v) (b : Together v w) : Together u w :=
  ⟨a.obj.trans b.obj, a.arr.trans b.arr⟩

lemma symm (a : Together u v) : Together v u := ⟨a.obj.symm,a.arr.symm⟩

lemma post (a : Together u v) {h} (t : GD.Map H I h) :
    Together (u.trans t) (v.trans t) :=
  ⟨congrArg (· ≫ h) a.obj, congrArg (· ≫ t.arr) a.arr⟩

lemma pre (a : Together u v) {h} (t : GD.Map I G h) :
    Together (t.trans u) (t.trans v) :=
  ⟨congrArg (h ≫ ·) a.obj, congrArg (t.arr ≫ ·) a.arr⟩

lemma transform (a : Together u v) : Nonempty (GD.Transform u v) :=
  ⟨.ofEq a.obj a.arr⟩

end Together
end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
