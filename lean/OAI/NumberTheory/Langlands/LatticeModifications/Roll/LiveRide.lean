module

public import OAI.NumberTheory.Langlands.LatticeModifications.Portrait
public import OAI.NumberTheory.Langlands.DG.Graph.Ride
public import OAI.NumberTheory.Langlands.AcToCategory

/-! # Spectator lifts on the live locus -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Roll

open _root_.CategoryTheory DG
open scoped Ac

variable {G : Graph} {T : Type} [Category* T]
    {C E N : Ac.{0}} [Tensor N]

structure LiveRide (V : Roll G T C) (r : G.Carriage N) (F : AF C E) (s : ActionA E N) where
  go (x a p) : V.live x p → V.live (r.sit x a) p →
    IsoA (s (F (V.obj x p)) a) (F (V.obj (r.sit x a) p))
  ray (x a) {p q : T} (g : p ⟶ q) (hp hq ip iq) :
    s.map (F.map (V.map x g)) (aid a) ≫ₐ (go x a q hq iq).hom =
      (go x a p hp ip).hom ≫ₐ F.map (V.map (r.sit x a) g)
  edge {x y} (e : G.edge x y) (a p hx hy ix iy) :
    s.map (F.map (V.stroke e p)) (aid a) ≫ₐ (go y a p hy iy).hom =
      (go x a p hx ix).hom ≫ₐ F.map (V.stroke (r.edge e a) p)
  push (x) {a b} (f : Mor a b) (p hx ia ib) :
    s.map (aid _) f ≫ₐ (go x b p hx ib).hom =
      (go x a p hx ia).hom ≫ₐ F.map (V.stroke (r.push x f) p)
  unit (x) : ∃ e : G.edge (r.sit x (tUnit _)) x, ∀ p hx ix,
    (go x (tUnit _) p hx ix).hom ≫ₐ F.map (V.stroke e p) =
      (s.unit _).hom
  assoc (x a b) : ∃ e : G.edge (r.sit (r.sit x a) b) (r.sit x (a ⊗ₒ b)),
    ∀ p hx ix iy iz,
      s.map (go x a p hx ix).hom (aid b) ≫ₐ
        (go (r.sit x a) b p ix iy).hom ≫ₐ F.map (V.stroke e p) =
      (s.assoc _ a b).hom ≫ₐ (go x (a ⊗ₒ b) p hx iz).hom

end OAI.NumberTheory.Langlands.LatticeModifications.Roll
