module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Tower.Bundle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reel
public import OAI.NumberTheory.Langlands.AG.GD.Cart
import OAI.NumberTheory.Langlands.AG.GD.Transform.GDTransform
import OAI.NumberTheory.Langlands.AG.GD.Map.Cart.TransportCart
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer

/-!
# Base change of a reel up to transform
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S : Shape R}

namespace Reframe.Equivariant

variable {P X Y Z : Space R.k}
  {p : P ⟶ S.inputs} {x : X ⟶ S.inputs} {y : Y ⟶ S.inputs} {z : Z ⟶ S.inputs}
  {k l m n : ℕ∞}
  {A : Reframe k p} {B : Reframe l x} {C : Reframe m y} {D : Reframe n z}

lemma arr_square
    {u : P ⟶ X} {v : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hu : A.Equivariant B u) (hv : A.Equivariant C v)
    (hf : B.Equivariant D f) (hg : C.Equivariant D g) (e : u ≫ f = v ≫ g) :
    hu.map.arr ≫ hf.map.arr = hv.map.arr ≫ hg.map.arr := by
  have h := (hu.trans hf).gd_congr (hv.trans hg) e
  rwa [hu.gd_trans, hv.gd_trans] at h

end Reframe.Equivariant

namespace Mint.Node.Map

lemma cone_forward
    {k : Type} [Field k] {P X Y Z : Node k}
    {a : P.Map X} {b : P.Map Y} {f : X.Map Z} {g : Y.Map Z}
    (pb : IsPullback a.f b.f f.f g.f)
    (arr : a.map.arr ≫ f.map.arr = b.map.arr ≫ g.map.arr)
    (cf : f.map.Cart) (cb : b.map.Cart) (sb : b.Strict)
    {T : Node k} {u : T.Map X} {v : T.Map Y} (h : (u.trans f).Agrees (v.trans g)) :
    ∃ w : T.Map P, u.Agrees (w.trans a) ∧ (w.trans b).Agrees v := by
  have h' : Nonempty (GD.Transform (u.map.trans f.map) (v.map.trans g.map)) := h
  obtain ⟨z, W, β, hb, e, -⟩ := cf.cone pb arr cb h'.some
  refine ⟨⟨z,W,?_⟩,⟨β⟩,⟨GD.Transform.ofEq hb e⟩⟩
  rw [← sb]
  intro t ht
  apply v.sub
  rw [← hb]
  simpa using ht

end Mint.Node.Map

namespace Lug

variable [ReelBase R] {l : ℕ}
  (Z : Lug S l) {q q' : Eon} {a : ℕ}
  (h : q.Valid S a) (h' : q'.Valid S a) (e : q ≤ q')
  (i : R.I) (k : l ≤ q.l) (k' : l ≤ q'.l) (α : Type) [Finite α]

lemma view_cart : (Z.view h i k α).map.Cart :=
  (Z.twist (h.reed i α) k).equivariant.actor_cart

lemma step_cart
    {T : Node R.k}
    (u : T.Map (Z.node h i k α)) (v : T.Map (h'.node i α))
    (H : (u.trans (Z.view h i k α)).Agrees (v.trans (h.step h' e i α))) :
    ∃ w : T.Map (Z.node h' i k' α),
      u.Agrees (w.trans (Z.step h h' e i k k' α)) ∧
      (w.trans (Z.view h' i k' α)).Agrees v := by
  refine Node.Map.cone_forward ?_ ?_ (Z.view_cart ..) (Z.view_cart ..) (Z.view_strict ..) H
  · exact Z.swivel_pullback (h.down h' e i α) k' k
  · exact (Z.swivel_equivariant (h.down h' e i α) k' k).arr_square
      (Z.twist (h'.reed i α) k').equivariant (Z.twist (h.reed i α) k).equivariant
      (h.down h' e i α).eqv (Z.swivel_map _ _ _)

lemma bundle (Z : Lug S l) (i : R.I) (a : ℕ) {m : ℕ}
    (le : l ≤ m) (α : Type) [Finite α] :
    (Z.reel i a le α).Bundle (S.reel i a m α) (fun _ => Z.view ..) where
  strict _ := Z.view_strict ..
  cart {x y} e _ u v h := by
    obtain ⟨w,⟨γ⟩,b⟩ := Z.step_cart x.2.1 y.2.1 e i (le.trans x.2.2) (le.trans y.2.2) α u v h
    exact ⟨w,⟨γ.symm⟩,b⟩

end Lug

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
