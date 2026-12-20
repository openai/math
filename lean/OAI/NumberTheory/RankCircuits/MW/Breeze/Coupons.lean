/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Breeze.Vertical

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Breeze
open NSA Growth ScaleSeq HX HX.Obj Square Igneous Freeze

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Assembly VF
open scoped Square.CastFees
variable [PlaceAPI] [SQ.Passage]
variable {z : Archive}


open Param

theorem card (z : Archive) : (Fintype.card (Dot z.E) : ℝ) = z.rankR := by
  exact congrArg Nat.cast (Fintype.card_fin _)

theorem full_L (z : Archive) (p : Param) :
    L z.rankR p = p.θ^2 * (p.panel (Dot z.E)).swap.charge := by
  change _ = _ * (Panel.diag (n:=Dot z.E) p.v p.h (fun _ => p.c)).charge
  rw [Panel.charge_diag,L,Real.exp_add,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card]
  ring

theorem spin (z : Archive) (p : Param) (t : ℝ) :
    Palette.spin p.h p.v p.c (t/z.rankR) = (step z.rankR p t).panel (Dot z.E) := by
  rw [Palette.spin,card,div_mul_cancel₀ _ z.rankR_pos.ne',←mul_div_assoc]
  rfl

namespace Seat
variable (D : Seat z) (F : Cab z)

theorem coupon {a} (pos : 0 ≤ a) (r : F.Rent D.desk.s D.N a) :
    F.Coupon D.desk.s D.N a D.u := by
  obtain ⟨_,l⟩ := D.lets F pos r
  constructor
  · intro p j h
    rw [←D.own F h p,←lease,full_L]
    have diag : (p.panel (Dot z.E)).Diagonal := ⟨_,rfl⟩
    have q : D.desk.Lease couponCap (D.Y F (p.panel (Dot z.E))) (a * (p.panel (Dot z.E)).charge) :=
      (D.lease ..).mpr (r.sharp _ diag)
    exact (D.lit F h).sale l diag q

  · intro p n j h t pt
    rw [← D.own F h]
    apply D.moreau
    have pp := z.rankR_pos
    have m : 0 < (D.chart F h).ρ := sq_pos_of_ne_zero n
    have v := (D.lit F h).ray m l p.h p.v p.c (div_pos pt pp)
    rw [spin,card,show (D.chart F h).ρ = p.θ^2 from rfl] at v
    rw [L,b]
    convert v using 1 <;> field_simp

end Seat

theorem coupons (F : Cab z) : F.Coupons where
  needle h := (Seat.needle z h).coupon F zero_le_one
  boot' := (Seat.shoe z).coupon F le_rfl
