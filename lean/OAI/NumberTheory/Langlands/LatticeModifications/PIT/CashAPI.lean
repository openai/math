module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Relief
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cure
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Control
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun

/-! # Raw relief upper kit -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory

class ReliefAPI : Prop where
  bends {I D ι : Type} [AddCommGroup D] {M : Machine I}
      {e : Edict M D ι} : e.Basic → e.Bends

  sunny {I D ι : Type} [AddCommGroup D] {M : Machine I}
      {e : Edict M D ι} {d} {kill : Bool} (a : Sun M) :
    e.Basic → e.head.eff d → e.guard.OK e.st.U a.shot →
    a.Emits e.st.U e.toOrders d kill →
      ∃ η : (e.relief d).move.f ⟶ 𝟭 _, (∀ p, IsIso (e.program.test.gen.map (η.app p))) ∧
        (kill = true → ∀ p, (e.relief d).s.app p ≫ η.app p = 0)

open DG CategoryTheory.Limits

class CureAPI : Prop where
  vanish {I D ι : Type} [AddCommGroup D] {M : Machine I}
      {e : Edict M D ι} {a : Crew M D} {d} (s t : e.Packet) :
    let T := e.program.test
    e.Basic → a.Sound e → a.Cure e d (T.label t - T.label s) →
    ∀ {c : T.T.Obj} {f}, T.T.triCat.tri (T.gen.map ((e.relief d).s.app t)) (f : _ ⟶ c) →
      ∀ i : ℤ, 0 < i → Subsingleton ((T.T.hom (T.gen.obj s) c).H i)

class SquareAPI : Prop where
  apart {I D ι : Type} [AddCommGroup D] {M : Machine I}
      {e : Edict M D ι} (d : Fin 2 → D) :
    let T := e.program.test
    e.Basic → (∀ i, e.head.eff (d i)) → e.apart d →
    ∀ {C : DGCat.{0}} [Stable C] (X : (T.Rep C).Obj),
      (∀ i p, X.h.map (T.gen.map ((e.relief (d i)).s.app p)) = 0) →
      ∀ t, IsZero (X.h.obj (T.gen.obj t))

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
