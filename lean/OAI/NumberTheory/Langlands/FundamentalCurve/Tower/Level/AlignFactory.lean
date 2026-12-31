module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Launch
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Stock
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Weaving
import OAI.NumberTheory.Langlands.ED.Scalar.Valid.TileLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Budget
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.Ticket.Issue
import OAI.NumberTheory.Langlands.AlignPower
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.ShiftTransfer

/-!
# Building the factory
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Pairing HeckeLFunctions Align

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K]
variable {L : T.Level} {H : Harmonic L.ground.K}
local notation "K" => (L.groundKit H)

open ED Forms Sites
variable [L.CoreScores] [L.Running]

variable [Points B.k] {m : Metering (L.groundKit H)}
variable [Division] [Algebra K0 B.k] [Points.FramesAPI B.k]

theorem construct [Division.Laws] [Points.HeightAPI B.k] [L.TransversePrices]
    (hm : m.Valid) (hp : m.perp = L.transverseFee)
    (hb : L.transverse.BudgetLaw L.scalarHom)
    (hw : ∀ {ι : Type} {b : Back L ι}, b.Valid → Weaving b L.hScalar) :
    Factory m := by
  intro n _ ι J D P _ _ _ _ z r hz hr hc
  have ha : (r.booth z).Accurate m L.transverse := {
    toReady := hr.ready _ (OrderSale.map (X := z.test)) OrderSale.mul OrderSale.mono
    meter := hm
    tariff := L.transverse_tariff
    budget := hb
    injective hf := Spool.Placed.injective hf
    embeds hf := Spool.Placed.embeds hf
    perp hf x hx := by rw [hp]; exact Spool.Placed.perp hf x hx }
  have hℓ : (r.booth z).Linked m z.o z.test ((K).full ((K).ord n)) z.s := {
    safe := hr.injective
    sale := id
    covers := hc
    perp w x hx := by rw [hp]; exact L.transverseFee_tr w hx }
  exact ⟨hz, ha.toReady, ha.tariff, hw ha.back, (ha.powered (hw ha.back)).transfers,
    fun he ht t => t.issue ha hℓ he ht⟩

open ArithmeticIntersections

public theorem factory [Division.Laws] [PencilExtension.{0}] [Framed.ProductLaw]
    [Points.HeightAPI B.k] [HaveDiffuse] [Uncountable B.k]
    [L.TransversePrices] [HavePricing] [L.Stock] [L.H.Coherent]
    (hs : L.hScalar.Valid)
    (hr : ∀ a, L.H.kEnd (L.scalarHom (algebraMap K0 B.k a)) = L.hScalar a)
    (hm : m.Valid) (hp : m.perp = L.transverseFee) :
    Factory m := by
  obtain ⟨_, t⟩ := HavePricing.full L.H
  apply construct hm hp (L.transverse_tariff.budgetLaw t _)
  intro ι b hb
  obtain ⟨Z,hZ,x,hx⟩ := Stock.diffuse_spect (L := L)
  have hpos : (Spool.hard L Z).Pos := lt_of_lt_of_eq zero_lt_one hZ.symm
  exact weaving hb hs (hs.tileLaw t _) hr hpos hx

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
