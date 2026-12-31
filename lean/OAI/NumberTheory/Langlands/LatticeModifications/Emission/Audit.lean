module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Screen
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Cashier

/-!
# Using the restricted generators

We want to check equalities of arrows by agreement on a smaller set
of seeds. This makes emission laws calculable. A typical verification
of `Detects` goes via the screen just on the smaller inventory.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open _root_.CategoryTheory DG PIT
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D] {e : D → Prop}
variable {ι : Type} {L : Lab ι} {m : Seal.Mode}

variable {x : Lot K I} {y : Lot K J}
variable {A : Screen x e L} {B : Screen y e L}

namespace Screen

def Detects (A : Screen x e L) (m : Seal.Mode) : Prop :=
  ∀ {V : L.Venue} {g : (x.seeds e).Rep V.C.Obj} {f : (A.sec m).C ⟶ V.C},
    ((A.key m).post f.h ≅ g.pre (x.take e)) → A.scene.Check m V g f

lemma Detects.unique (d : A.Detects m)
    {V : L.Venue} {f g : (A.sec m).C ⟶ V.C}
    (h : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (V.P.price z))
    {r s : ℝ} (p : A.scene.Runs m V.P.price r f) (q : A.scene.Runs m V.P.price s g)
    (i : (A.key m).post f.h ≅ (A.key m).post g.h) : f = g :=
  (d (g := (A.gen m).post g.h) i h p ⟨⟨Iso.refl _⟩, q⟩).symm

/-- Scene seen on the core seeds. -/
@[instance_reducible]
def mini (A : Screen x e L) : Scene L where
  house := A.house
  seed := x.core.seeds e
  eval := A.eval.pre (x.take e)

lemma detects [SealLaw] (b : A.mini.Ready)
    {u : (A.mini.sec m).C ⟶ (A.sec m).C} {r : ℝ}
    (w : A.mini.At m (A.sec m).P.price (A.key m) r u)
    (iso : IsIso u) : A.Detects m :=
  fun i => Scene.At.check_base (A := A.scene) (e := x.take e) w b iso i

end Screen

variable [Serre.Available.{0}] {b : x.U.Branch y.U} {P : Projector x y b}

namespace Projector.Emits

variable {f : (A.sec m).C ⟶ (B.sec m).C} {r : ℝ}

def post (a : P.Emits m A B r f) {E : DGCat.{0}} (g : (B.sec m).C ⟶ E) :
    (a.admits.signal e).Carry ((A.key m).post (f ≫ g).h) ((B.key m).post g.h) :=
  (a.carries.some.post g.h).left ((A.key m).postIso (f.hComp g))

lemma checkAcross (a : P.Emits m A B r f) (d : A.Detects m)
    {E E' : DGCat.{0}} {g : (x.seeds e).Rep E.Obj} {g' : (y.seeds e).Rep E'.Obj}
    {F : E ⟶ E'}
    (c : (a.admits.signal e).Carry ((g.pre (x.take e)).post F.h)
      (g'.pre (y.take e))) :
    A.scene.CheckAcross m g B.scene m g' f F := by
  intro V h k i
  apply d
  exact Signal.Carry.compare (a.admits.full e) (a.post k)
    (((c.post h.h).right (Graph.Rep.isoPre i (y.take e))).left
      ((g.pre (x.take e)).postIso (F.hComp h)))

end Projector.Emits
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
