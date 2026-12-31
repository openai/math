module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Cell
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GlimmerAPI.Sunny
public import OAI.NumberTheory.Langlands.LatticeModifications.DrawShadow
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Push.PushCost

/-! Metering a seed seen in the relief tester, at one packet. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill

variable {I D ι : Type} {M : Machine I} [AddCommGroup D] (B : Playbill M D ι)

def Glows (a : D) (δ : ℝ) :=
  B.edict.head.eff a ∧ ∃ c : Sun M, ∃ k,
    B.edict.guard.OK B.edict.st.U c.shot ∧
    c.Emits B.edict.st.U B.edict.toOrders a k ∧
    B.reader.Visible B.edict.st.U c δ

namespace Cell

variable {B} {n} (P : B.Stocked n)
    {x : B.seeds.Obj} {p : B.edict.Packet}
    {Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint B.studio.heart} (g : Y.Good 1)
    {X : (B.test.Rep Y.metal.C).Obj} (see : B.studio.Seen Y x X)
    {R : ℚ} {b d : ℝ} (bank : B.Bank R b) (cell : B.Cell x p R d)

include P g see bank cell

lemma price_mass :
    Y.metal.price.mass ((B.test.atPacket _ p).h.obj X) ≤ b*d :=
  (see.mass cell.live g).le.trans (cell.len_le P bank)

lemma price_cost [GlimmerAPI] [Test.PushLaw]
    {a : D} {δ : ℝ} (v : B.Glows a δ) :
    (B.edict.relief a).evalCost Y.metal.price X p ≤
      2 * (δ * (b*d)) := by
  obtain ⟨eff,c,k,ok,em,vis⟩ := v
  obtain ⟨η,i,e,go,_⟩ := GlimmerAPI.sunny c P.basic eff ok em
  exact see.cost_push cell.live g (B.edict.relief a) (η.app p) (i p) _ (e p)
    (cell.defect_le P bank vis (go p))

end Cell
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
