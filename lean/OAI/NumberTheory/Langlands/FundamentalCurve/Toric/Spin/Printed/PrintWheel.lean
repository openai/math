module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Sensor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.StampAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wheel

/-!
# Printed shelves have spoke wheels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open scoped Ac Reg

variable {B : Base} [Coherent B.R] {G : Type} [Finite G]
variable {s : Spin} {H : HB B.R s.A} {S : SectorRay B G} {c : Fin s.d → ℝ}

namespace Spin.Printed
variable (r : s.Printed H S c)

@[implicit_reducible] def frame : Reg B.R :=
  ⟨_, r.alive_shelf⟩

variable [Fintype s.posn]

def wheel : Wheel s.posn r.frame where
  spoke := s.stamp H
  mass a := by rw [r.stamp_rank, Nat.card_eq_fintype_card]; rfl
  full := by rw [Finset.sup_univ_eq_iSup]; exact r.stamp_sup

lemma vibrant (p : Nat.Primes) (pr : p ≠ S.r) (ne : p.val ≠ 2) (t : ℝ) :
    r.wheel.Vibrant (B.prime p) t := r.sp_stamp_sup p pr ne t

end Spin.Printed
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
