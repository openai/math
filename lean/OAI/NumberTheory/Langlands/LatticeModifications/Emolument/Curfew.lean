module

public import OAI.NumberTheory.Langlands.LatticeModifications.TellerWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Redeem
import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Noon

/-!
# Room curfew

Multiples of the scalar at depth ≥ the nominal width:
annulling the whole transformation in the paid display.
This sharpens the scalar support datum.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open PIT Wall Teller Supply
open scoped NNRat

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {v : Viewer M} {w : Wharf M} {Q : Counter S w.st.F} (D : Deposit w.st v Q)

def Curfew : Prop :=
  ∀ q : ℚ≥0, 0 < q → D.q.W ≤ (q : ℝ) * D.price.depth →
    let d := q • Q.costs.scalar
    let e := D.edict w
    let m := Q.relief e Q.bill
    Q.Fails _ m d ∧ (m d).core.s = 0 ∧ ∀ C, ((m d).mark C).s = 0

variable {D}

theorem curfew [Deposit.BillingLaw] [ReliefAPI] [Test.PushLaw] (g : D.Window w) :
    Curfew D := by
  intro q p big d e m
  have h := g.honest
  have em : ∃ a, D.teller.emits (q • Q.costs.scalar.val) a true := by
    by_cases z : Q.costs.scalar.val = 0
    · simpa [z] using g.toPosted.kill true
    · exact ⟨_,q,p,(z · |>.elim),rfl,rfl,fun _ => big⟩
  obtain ⟨a,ga,emit⟩ := h.radiant (d := d) em
  obtain ⟨η,t,k⟩ := ReliefAPI.sunny a h.basic (Q.accord.eff d) ga emit
  exact ⟨⟨η,t,k rfl⟩, nullified _ η t (k rfl)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
