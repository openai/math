module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Treasury
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.SwapKit
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Spring
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Dividend
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Breeze
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Hedge
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Postage
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Paving
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Transit
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Operating.Tuning

/-!
# Treasury assembly
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak
open scoped Ac _root_.Topology

theorem TreasuryKit.build [PrintingKit] [PeriodKit] [CouponKit.{0}] [CouponKit.{1}]
    [OpenWater] [Clerk.SwapKit] [Pillar.SpringKit] [Clerk.BankKit] : TreasuryKit where
  receives v e := by
    rename_i Q paint offers allows
    have o := v.operating
    have slack := o.gates.slack
    have stable := v.stable e.detector
    have bank : Clerk.Bank Q paint := {
      basic := o.basic
      cone := e.cone
      ceiling := e.ceiling
      bite := e.bite
      bound := e.bound
      wind := o.wind
      coupon := fun hj =>
        ((tendsto_id.prodMk tendsto_const_nhds).eventually
          (stable.coupon hj 0 .zero)).mono fun _ h a x => h a x x
    }
    refine {
      vetted := v
      economy := e
      ci := o.ci
      pin := o.pin
      bank := bank
      operational := {
        basic := o.basic
        slack := slack
        sound := fun d => PeriodKit.sound (o.basic.good d)
        stable := stable
        paved := v.paved e.detector
        season := ?_
      }
      sealed := v.paid.sealed o stable
    }
    intro R f k u g p
    have profit := v.paid.profit (Clerk.BankKit.price bank) e slack g p
    exact ⟨profit, v.inherits e.detector g profit⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
