module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.Ticket
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.Link
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.Accurate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Aligns
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.DeskDisplay
import OAI.NumberTheory.Langlands.FundamentalCurve.SeeOps
import OAI.NumberTheory.Langlands.BudgetImage

/-!
# From ticket to approximation
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {ι : Type}
open Pairing
variable {n : ℕ} {K : Kit B.k} {b : Bunch K.G.Z n} {J P : Type}
open Sites Forms Trop
variable [Points B.k] [AddCommGroup P] [Lattice P]
variable {m : Metering K} {ℓ : L.H.TorsionLength}
variable {D : Display B.k} {o : Orders D P} {X : D.Test} {s : o.S}
variable {F : Panel K b X.base.unop} {d : Desk L ι J K b P}

variable [NeZero n] [Module ℝ P] [o.Law]

public theorem Ticket.issue (ha : d.Accurate m ℓ) (hl : d.Linked m o X F s)
    {z p e δ ε t} (hp : o.Fits s p) (he : o.Fits s e)
    (h : d.Ticket (m.marking b) ℓ z (p-e) (-p-e) δ ε)
    (hd : δ ≤ t) (hε : ε ≤ t) :
    ∃ E, Approx o X F m s z p e t E := by
  obtain ⟨Y,C,ρ,u,U,V,w,hY,hρ,hp',hq,hc,hlift,hm⟩ := h
  obtain ⟨f,a,hf,hx,hy⟩ := ha.toReady.displays hY hρ hp' hq hc
  -- Operators display a fraction of the right order, both ways.
  obtain ⟨v,hv,hcash⟩ := OrderSale.test hl.safe hp he (hl.sale hx) (hl.sale hy)
    (by rw [← map_mul, Units.mul_inv, map_one])
  obtain ⟨x,hclose,hw⟩ := hlift f a hf
  let lift := Trop.map a (U.term - V.term)
  -- Use v as the principal correction to the square witness.
  refine ⟨Trop.map (incCut o X F s).hom lift - prin _ v,
    ⟨x,hclose.trans hd,lift,hw,?_⟩,?_⟩
  · rw [sub_sub_cancel]
    exact ⟨1,by decide,v,by simpa only [Nat.cast_one] using hv,by simp⟩
  -- Transverse slimness: normalize and apply the lattice budget.
  refine hl.slim ha.meter (fun j hj => ?_)
  have := ha.meter.regular
  have : K.meter.Carries m.perp := ha.meter.transverse
  have : K.meter.Carries K.meter.height := ha.meter.total
  have hok : (d.posedReading F j).OK K.meter := F.ok ha.meter.toValid _
  unfold lift
  rw [← Trop.map_comp]
  refine le_trans ?_ hε
  refine Arith.TorsionLength.BudgetLaw.of_embedding ha.budget (hok.see hj)
    (ha.injective hf.placed) (ha.embeds hf.placed)
    (ha.perp hf.placed) _ (fun i => ρ (d.pick (j i))) ?_
    (v := fun i => unitAt u (j i)) ?_ (c := w) ?_
  · intro i c
    rw [← hf.eval]
    change _ = ((d.posedReading F j).see hj).eval i (Sites.Reg.inc _ (F.cut _))
    rw [Reading.see_inc]
    exact (F.eval_cut ..).symm
  · exact cash_see hcash hj
  · exact fun i => hm (j i)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk
