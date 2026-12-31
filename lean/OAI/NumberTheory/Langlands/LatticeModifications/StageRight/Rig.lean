module
public import OAI.NumberTheory.Langlands.Stock.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Studio
public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# Wire marks for actors

`Rig`: wire identification in each live packet, on vertices in a
selected graph. Think of the graph as "the Last part".
`Mark`: policy for appending a particular spectator at a particular vertex.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.StageRight

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {A : Ac.{0}} [Tensor A] {S : Store}
    {ι : Type} {U : Studio ι} {J : Graph}

structure Rig (W : Stock A S) (j : J.Map U.seed) where
  bank : S.Region
  view : AF U.heart.C W.C
  wire (x p) : U.roll.live (j.obj x) p → A
  rim (x p h) : IsoA (view (U.roll.obj (j.obj x) p)) (W.F (wire x p h))

namespace Rig

variable {W : Stock A S} {j : J.Map U.seed} (r : Rig W j)

def ray (x) {p q : U.test.Packet} (f : p ⟶ q) (h k) :
    W.arr (r.wire x p h) (r.wire x q k) :=
  (r.rim _ _ _).inv ≫ₐ r.view.map (U.roll.map _ f) ≫ₐ (r.rim _ _ _).hom

def edge {x y} (e : J.edge x y) (p h k) : W.arr (r.wire x p h) (r.wire y p k) :=
  (r.rim _ _ _).inv ≫ₐ r.view.map (U.roll.stroke (j.map e) p) ≫ₐ (r.rim _ _ _).hom

structure Mark (x : J.Obj) (a : A) (y : J.Obj) where
  live (p) : U.roll.live (j.obj x) p ↔ U.roll.live (j.obj y) p
  step (p h k) : IsoA (r.wire x p h ⊗ₒ a) (r.wire y p k)
  ray_step {p q : U.test.Packet} (f : p ⟶ q) (h k h' k') :
    W.A.wr (r.ray x f h h') a ≫ₐ W.F.map (step q h' k').hom =
      W.F.map (step p h k).hom ≫ₐ r.ray y f k k'
  column (c : W.arr (tUnit A) a) : W.stored.Supports r.bank c →
    ∃ e : J.edge x y, ∀ p h k, r.edge e p h k =
      W.F.map (tRUnit _).inv ≫ₐ W.A.wl _ c ≫ₐ W.F.map (step p h k).hom
  row (b : W.arr a (tUnit A)) : W.stored.Supports r.bank b →
    ∃ e : J.edge y x, ∀ p k h, r.edge e p k h =
      W.F.map (step p h k).inv ≫ₐ W.A.wl _ b ≫ₐ W.F.map (tRUnit _).hom

structure Good [Abel A] [Measured A] : Prop where
  bank : S.Bank r.bank
  scale : r.view.Scales 1
  spare (x) {p q : U.test.Packet} (f : p ⟶ q) (h k) :
    W.stored.Supports r.bankᶜ (r.ray x f h k)
  thin {x y} (e : J.edge x y) :
    ∃ t, S.Tiny t ∧ ∀ p h k, W.stored.Supports (t ⊔ r.bankᶜ) (r.edge e p h k)
  supply (x a) : ∃ b y, len A a = len A b ∧ Nonempty (r.Mark x b y)

end Rig
end OAI.NumberTheory.Langlands.LatticeModifications.StageRight
