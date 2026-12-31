module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun.Glimmer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CashAPI

/-! A strengthening of the relief kit. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory

class GlimmerAPI : Prop where
  sunny {I D ι : Type} [AddCommGroup D] {M : Machine I}
      {e : Edict M D ι} {d} {kill : Bool} (c : Sun M) :
    e.Basic → e.head.eff d → e.guard.OK e.st.U c.shot →
    c.Emits e.st.U e.toOrders d kill →
      ∃ η : (e.relief d).move.f ⟶ 𝟭 _, (∀ p, IsIso (e.program.test.gen.map (η.app p))) ∧
        (∀ p, (e.relief d).s.app p ≫ η.app p = e.program.arrow p p (c.glimmer _)) ∧
        (∀ p : e.Packet, e.program.Go false p.val p.val (c.glimmer _)) ∧
        (kill = true → ∀ p, (e.relief d).s.app p ≫ η.app p = 0)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
