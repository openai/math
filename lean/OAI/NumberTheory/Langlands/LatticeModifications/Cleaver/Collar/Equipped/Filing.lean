module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Quartz.Resonance
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Etching
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.LoginProof
import OAI.NumberTheory.Langlands.LatticeModifications.Quay

/-! # Stock availability -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
open PIT Supply Wall Cache Emission Peak Rees Teller _root_.CategoryTheory

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F G : Face} {m : T.Records} {p : x.Wide}
    {r : Roster} {S : Wall.Shape r}
variable [Serre.Available.{0}]
variable {h : Perch x U F G m} {D : Collar h p S}
variable {b : x.Buttons} {n : ℕ → ℕ}
open DG

variable [DepositLaw] [DayLaw] [CanvasLaw] [CastLaw] [PackLaw] [Test.RFLaw]

theorem Equipped.stock (h : D.Equipped b n) (w : D.Gears b n)
    (e : D.Receivers) (v : e.OK) : w.Stock e := by
  obtain ⟨X,Y⟩ := h
  obtain ⟨_,x⟩ := X.shade
  obtain ⟨_,y⟩ := Y.shade
  let ax := X.welcome (X.served.dawn.loginWith x)
  let ay := Y.welcome (Y.served.dawn.loginWith y)
  exact ⟨w.qx.good, w.qy.good, _,_,
    w.qx.echo X ax v.1, w.qy.echo Y ay v.2⟩

variable [AngleLaw] [Forge.DialLaw]

theorem Equipped.canFile (h : D.Equipped b n) : D.CanFile b n := by
  obtain ⟨X,ax⟩ := h.1.has_check
  obtain ⟨Y,ay⟩ := h.2.has_check
  exact ⟨⟨⟨_,_,X,Y⟩,ax,ay⟩, h.stock,
    fun _ _ r s => ⟨h.1.quartz r,h.2.quartz s⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
