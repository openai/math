module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
public import OAI.NumberTheory.Langlands.Voyage
public import OAI.NumberTheory.Langlands.AG.GD.Map.Cart.TransportCart

/-!
# Pulling back a node map
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node

open Set _root_.CategoryTheory AG Space

variable {k : Type} [Field k]
  {P X Y : Node k} {A B : Space k} {G : GD A} {H : GD B}

lemma by_arr {v w : Y.Map X} (e : v.map.arr = w.map.arr) : v = w := by
  obtain ⟨f,F,_⟩ := v
  obtain ⟨g,J,_⟩ := w
  obtain rfl : f = g := GD.sameObj (F := F) (F' := J) e
  obtain ⟨⟩ := F
  obtain ⟨⟩ := J
  cases e
  rfl

lemma backfill {t : P.Map X} (ht : t.Strict)
    {p : P.space ⟶ A} {N : GD.Map P.gd G p} (n : N.Cart)
    {x : X.space ⟶ B} {F : GD.Map X.gd H x} (f : F.Cart)
    {a : A ⟶ B} {J : GD.Map G H a}
    (sq : IsPullback t.f p x a)
    (comm : t.map.arr ≫ F.arr = N.arr ≫ J.arr)
    {u : Y.Map X} {v : Y.space ⟶ A} {V : GD.Map Y.gd G v}
    (e : u.map.arr ≫ F.arr = V.arr ≫ J.arr) :
    ∃ w : Y.Map P, w.map.arr ≫ N.arr = V.arr ∧ w.trans t = u := by
  have i := GD.sameObj (F := u.map.trans F) (F' := V.trans J) e
  obtain ⟨z,zz,zy⟩ := sq.exists_lift u.f v i
  obtain ⟨W,e₁,e₂⟩ := GD.Map.Cart.strict_cone sq (f.arrowback sq comm n) zz zy e
  have sub : ptMap z ⁻¹' P.cap ⊆ Y.cap := by
    rw [← ht]
    intro y hy
    exact u.sub (show ptMap u.f y ∈ X.cap by rw [← zz]; simpa using hy)
  exact ⟨⟨z,W,sub⟩,e₂,by_arr e₁⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
