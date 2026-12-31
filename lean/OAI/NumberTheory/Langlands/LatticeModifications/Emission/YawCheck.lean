module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Audit

/-!
# Checkout across yaw change
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open _root_.CategoryTheory DG PIT
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D] {e : D → Prop}
variable {D' : Type} [AddCommGroup D'] {e' : D' → Prop}
variable {ι : Type} {L : Lab ι} {κ : Type} {M : Lab κ}
variable {m m' : Seal.Mode}

variable {x : Lot K I} {y : Lot K J}
variable {A : Screen x e L} {B : Screen y e L} {X : Screen x e' M} {Y : Screen y e' M}
variable [Serre.Available.{0}] {b : x.U.Branch y.U} {P : Projector x y b}

def Signal.Carry.yaw {h : P.Admits} {C : Type*} [Category* C]
    {R : (x.core.seeds e').Rep C} {S : (y.core.seeds e').Rep C}
    (c : (h.signal e').Carry R S) (g : Graph.Map (relief e) (relief e')) :
    (h.signal e).Carry (R.pre ((Graph.Map.id _).box g)) (S.pre ((Graph.Map.id _).box g)) where
  iso i := c.iso (i.1,g.obj i.2)
  isIso f := by
    have := c.isIso (((Graph.Map.id x.core.graph).box g).map f)
    cases f <;> exact this
  commute f := by
    have := c.commute (((Graph.Map.id x.core.graph).box g).map f)
    cases f <;> exact this

omit [Serre.Available] in
private lemma Lot.box_take {C : Type*} [Category* C]
    (R : (x.seeds e').Rep C) (g : Graph.Map (relief e) (relief e')) :
    (R.pre ((Graph.Map.id _).box g)).pre (x.take e) =
      (R.pre (x.take e')).pre ((Graph.Map.id _).box g) := by
  change R.pre ((x.take e).comp ((Graph.Map.id _).box g)) =
    R.pre (((Graph.Map.id _).box g).comp (x.take e'))
  rw [Lot.take,Lot.take,Graph.Map.box_comp,Graph.Map.box_comp]
  rfl

lemma Projector.Emits.checkAcross_yaw {f : (A.sec m).C ⟶ (B.sec m).C}
    {F : (X.sec m').C ⟶ (Y.sec m').C} {r s : ℝ}
    (h : P.Emits m A B r f) (d : A.Detects m) (k : P.Emits m' X Y s F)
    (g : Graph.Map (relief e) (relief e')) :
    A.scene.CheckAcross m ((X.gen m').pre ((Graph.Map.id _).box g))
      B.scene m ((Y.gen m').pre ((Graph.Map.id _).box g)) f F := by
  apply h.checkAcross d
  rw [Lot.box_take,Lot.box_take]
  exact k.carries.some.yaw g

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
