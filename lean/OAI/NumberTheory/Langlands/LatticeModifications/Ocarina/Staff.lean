module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Radio
public import OAI.NumberTheory.Langlands.DG.Graph.Carriage

/-! # Actor requirements on two-axis diagrams

Like P4 Roll and LiveRide, but omit liveness from the raw data, and
specify the actor operations used without requiring an action.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina

open _root_.CategoryTheory DG
open scoped Ac

structure Staff (G : DG.Graph) (T : Type) [Category* T] (C : Ac.{0}) where
  obj : G.Obj → T → C
  map (x) {p q : T} : (p ⟶ q) → Mor (obj x p) (obj x q)
  stroke {x y} (e : G.edge x y) (p) : Mor (obj x p) (obj y p)

variable {G : DG.Graph} {T : Type} [Category* T]
  {C N : Ac.{0}} [Abel C] [Tensor N]

structure Plays (V : Staff G T C) (live : G.Obj → T → Prop)
    (r : G.Carriage N) (s : Radio C N) where
  go (x a p) : live x p → live (r.sit x a) p →
    IsoA (s.atKey a (V.obj x p)) (V.obj (r.sit x a) p)
  ray (x a) {p q : T} (g : p ⟶ q) (hp hq ip iq) :
    (s.atKey a).map (V.map x g) ≫ₐ (go x a q hq iq).hom =
      (go x a p hp ip).hom ≫ₐ V.map (r.sit x a) g
  edge {x y} (e : G.edge x y) (a p hx hy ix iy) :
    (s.atKey a).map (V.stroke e p) ≫ₐ (go y a p hy iy).hom =
      (go x a p hx ix).hom ≫ₐ V.stroke (r.edge e a) p
  push (x) {a b} (f : Mor a b) (p hx ia ib) :
    (s.tune f).app _ ≫ₐ (go x b p hx ib).hom =
      (go x a p hx ia).hom ≫ₐ V.stroke (r.push x f) p
  unit (x) : ∃ e : G.edge (r.sit x (tUnit N)) x, ∀ p hx ix,
    (go x (tUnit N) p hx ix).hom ≫ₐ V.stroke e p = s.unit.app _
  assoc (x a b) : ∃ e : G.edge (r.sit (r.sit x a) b) (r.sit x (a ⊗ₒ b)),
    ∀ p hx ix iy iz,
      (s.atKey b).map (go x a p hx ix).hom ≫ₐ
        (go (r.sit x a) b p ix iy).hom ≫ₐ V.stroke e p =
      (s.join a b).app _ ≫ₐ (go x (a ⊗ₒ b) p hx iz).hom

end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
