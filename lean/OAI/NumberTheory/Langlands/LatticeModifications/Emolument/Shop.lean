module

public import OAI.NumberTheory.Langlands.LatticeModifications.TellerBerth
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Compensated
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Candor
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Payroll

/-!
# Salary license at a berth

This is pegged to actual payments via leases when the office and edict
arise at a shutter.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open PIT Teller Wall Counter.Covenant

variable {I : Type} {M : Machine I} {D : Type} [AddCommGroup D]
  {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
  {Q : Counter S σ} (b : Berth M D Q)

structure Shop (o : Office M D) (n : ℕ) : Prop where
  compensated : Compensated b.B o n
  bends : b.B.edict.Bends
  eff (d : Q.E) : b.B.edict.head.eff (b.bill d)
  handshake : Q.Handshake b.B.test b.relief n
  candor {Y : Mint b.B.reader.heart} : Y.Good 1 → Candor b.B.studio Y n
  audited {Y : Mint b.B.reader.heart} (a) : Y.Good 1 →
    (cash Q b.B.test b.relief Y.metal.price a).Valid n →
      Audited Q b.B.test b.relief Y.metal.price a

lemma Shop.relief {b : Berth M D Q} {o n}
    (s : Shop b o n) (d : Q.E) :
    b.relief d = s.bends.push (s.eff d) :=
  s.bends.relief _

class CandorLaw : Prop where
  candor {ι : Type} {U : Studio ι} {n} {Y : Mint U.heart} :
    U.Correct n → Y.Good 1 → Candor U Y n

theorem shop [CastLaw] [CandorLaw] [ReliefAPI] [PayrollLaw]
    {o : Office M D} {n} (stock : b.B.Stocked n) (pad : 0 ≤ b.B.edict.st.pad)
    (l : o.Laws b.B.edict) (h : Q.Bond b.B.edict b.bill) :
    Shop b o n where
  compensated := compensated stock pad l
  bends := ReliefAPI.bends h.basic
  eff := h.accord.eff
  handshake := h.handshake stock.correct.rich
  candor := CandorLaw.candor stock.correct
  audited _ y := PayrollLaw.audited stock.correct.rich y.metal.complete

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
