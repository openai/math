/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Stage.Belt
public import OAI.NumberTheory.RankCircuits.MW.Stage.Adelic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Square Square.Curve
open scoped Square.CastFees

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Stage
open Tariff
open scoped Bounds

variable {z : Station} (S : Stage z)
variable [PlaceAPI]
variable [SQ.Passage]


open Desk

namespace Loan

variable {S} (L : S.Loan)

def depth : ℝˢ := L.e * L.p.log

@[internal] def bond : z.k.K := ★[p := L.p, e := L.e]((p.val : _) ^ (e : ℤ))

def debit : Tariff z.k := arch L.depth - prin L.bond

theorem cost : (arch L.depth).Cost L.bond := by
  unfold depth bond
  standardize
  apply Divisor.cost_arch.mpr
  rw [zpow_natCast]
  refine ⟨(isIntegral_natCast _).pow _,fun σ => ?_⟩
  rw [map_pow, map_natCast,norm_pow,Complex.norm_natCast,Real.exp_nat_mul,
    Real.exp_log (by exact_mod_cast Nat.Prime.pos (by exact Subtype.property _))]

theorem nz : L.bond ≠ 0 := by
  unfold bond
  standardize
  exact zpow_ne_zero _ (Nat.cast_ne_zero.mpr
    (Nat.Prime.ne_zero (by exact Subtype.property _)))

theorem debit_nn : 0 ≤ L.debit := sub_nonneg.mpr (L.cost.prin_le L.nz)
theorem debit_deg : L.debit.deg = L.depth := by simp [debit]
theorem x_eq : L.depth/z.n = L.x := by simp [depth,x,Params.fare,hintCast_hnatCast]

theorem depth_eq : L.depth/S.N = L.price := by rw [price,←L.x_eq,S.price_ratio]
theorem debit_amount : S.amount L.debit = L.price := by rw [amount,L.debit_deg,L.depth_eq]

theorem modest : S.Modest L.debit := .nn L.debit_nn (by rw [L.debit_amount]; exact L.price_mod)
theorem lite : S.Lite L.bond :=
  (Modest.arch (by rw [L.depth_eq]; exact L.price_mod)).lite L.cost

def paid (D : Tariff z.k) := L.inset (S.band D) (S.scalarIso (pivot D))

theorem paid_belt (D) : (S.adel D).Belt (L.paid D) L.bill S.k.roof.r L.p :=
  L.belt _ _

/-- Shared frame change from paid and debited. -/
def chart (D : Tariff z.k) : S.V.Aut :=
  (S.scalarIso (pivot D)).trans (S.scalarIso L.bond).symm

theorem forward_pow : (S.scalarIso L.bond).hom = z.ver S.s (z.powMat L.p L.e) := by
  rw [S.scalarIso_hom L.lite L.nz,sv]
  exact congrArg _ (by standardize; rfl)

theorem reverse_pow : (S.scalarIso L.bond).symm.hom = z.ver S.s (z.powMat L.p (-(L.e:ℤˢ))) := by
  rw [S.scalarIso_inv L.lite L.nz,sv]
  exact congrArg _ (by standardize; rw [zpow_neg])

def deskRef (D : Tariff z.k) := arch (D-L.debit).deg (k:=z.k)

variable {D : Tariff z.k}

theorem modest_ref (d : S.Modest D) : S.Modest (L.deskRef D) :=
  .arch (d.sub L.modest).amount

theorem chart_paid (d : S.Modest D) :
    (L.paid D).Flow (S.adel (L.deskRef D)) (L.chart D) ∧
    (S.adel (L.deskRef D)).Flow (L.paid D) (L.chart D).symm := by
  rw [deskRef,S.adel_arch]
  have b : z.u.Mod (S.band D) := by trop only [d.band]
  have a : z.u.Mod (S.band (D-L.debit)) := by trop only [(d.sub L.modest).band]
  have fare : S.band (D-L.debit) + z.fare L.p L.e =ₐ[z.u.v] S.band D := by
    rw [band, deg_sub,sub_div,L.debit_deg,L.x_eq,x, sub_add_cancel, band]; trop
  constructor
  · refine S.flow (S.k.slot_twist_back S.ok L.has L.near a b S.k.ready_coat fare)
      (by trop) ?_
    rw [← L.reverse_pow]
    simp [arc,paid,inset,chart]
  · refine S.flow (S.k.slot_twist S.ok L.has L.near a b S.k.ready_coat fare)
      (by trop) ?_
    rw [← L.forward_pow]
    simp [arc,paid,inset,chart]

theorem chart_debited (d : S.Modest D) :
    (S.adel (D-L.debit)).Flow (S.adel (L.deskRef D)) (L.chart D) ∧
    (S.adel (L.deskRef D)).Flow (S.adel (D-L.debit)) (L.chart D).symm := by
  constructor
  · rw [chart,Iso.hom_trans,S.scalarIso_inv L.lite L.nz,
      S.scalarIso_hom (S.pivot_lite d) (pivot_spec D).1,
      ← S.sv_mul L.lite.inv (S.pivot_lite d)]
    apply S.scalar_flow (d.sub L.modest) (L.modest_ref d) S.spare_hurdle
    refine ((cost_prin _).mul (pivot_spec D).2).mono ?_
    rw [prin_inv, deskRef, deg_sub,L.debit_deg,arch_sub,debit]
    apply le_of_eq; abel
  · rw [chart,Iso.symm_trans,Iso.symm_symm,Iso.hom_trans,S.scalarIso_hom L.lite L.nz,
      S.scalarIso_inv (S.pivot_lite d) (pivot_spec D).1,
      ← S.sv_mul (S.pivot_lite d).inv L.lite]
    obtain ⟨R,r,b⟩ := S.pivot_back D
    apply S.scalar_flow (L.modest_ref d) (d.sub L.modest) r
    refine (b.mul (cost_prin _)).mono ?_
    rw [deskRef,deg_sub,L.debit_deg,arch_sub,debit]
    apply le_of_eq; abel

theorem id_paid (d : S.Modest D) :
    (L.paid D).Flow (S.adel (D-L.debit)) (Hom.id _) ∧
    (S.adel (D-L.debit)).Flow (L.paid D) (Hom.id _) := by
  rw [show Hom.id _ = (L.chart D).symm.hom.comp (L.chart D) by ext; simp]
  exact ⟨(L.chart_debited d).2.comp (L.chart_paid d).1,
         (L.chart_paid d).2.comp (L.chart_debited d).1⟩

theorem align (d : S.Modest D) :
    (S.adel D).Align (S.adel (D-L.debit)) (Iso.refl _) (-L.bill) := by
  have f : (L.paid D).Align (S.adel (D-L.debit)) (Iso.refl _) 0 :=
    Label.flow_align (L.id_paid d).1 (by rw [Iso.symm_refl]; exact (L.id_paid d).2)
  simpa using ((L.paid_belt D).align S.enough).trans f

end Loan
end Stage
end OAI.NumberTheory.RankCircuits.MW
