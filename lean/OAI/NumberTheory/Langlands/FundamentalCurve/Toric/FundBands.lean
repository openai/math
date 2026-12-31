module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wheel.FeeOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.CabCut
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSMove
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wheel.Steer
import OAI.NumberTheory.Langlands.SatTensor

/-!
# Sector cost for tensors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Compatible R]
variable {ι : Type} [Fintype ι] [Nonempty ι]
variable {Z A B : Reg R} {v : R.Place} {T : ℝ}

/-- Cost in a generic neutral register. -/
def Reg.Pays (A : Reg R) (x : A.Cut) (c : ℝ) := ((-c : ℝ) : EReal) ≤ A.b.d x

namespace Reg.Pays
variable {x : A.Cut} {c : ℝ}

omit [Compatible R] in
theorem rat (h : A.Pays x c) : A.b.Rational x :=
  Bundle.d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le h).ne'

theorem pad (B : Reg R) (h : A.Pays x c) :
    (B ⊗ᵣ A).Pays (⊤ ⊗ₓ x) (B.b.rank * c) := by
  change ((-(B.b.rank * c) : ℝ) : EReal) ≤ (B.b.tensor A.b).d ((⊤ : B.Cut).tensor x)
  rw [Bundle.d_tensor B.b.rational_top h.rat,
    B.b.d_top, B.neutral.deg, EReal.coe_zero, zero_mul, zero_add,
    show R.rank (⊤ : B.Cut).obj = _ from B.rk_top,
    mul_comm B.b.rank c, ← neg_mul, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_right h (EReal.coe_nonneg.mpr B.pos.le)

theorem right (B : Reg R) (h : A.Pays x c) :
    (A ⊗ᵣ B).Pays (x ⊗ₓ ⊤) (B.b.rank * c) := by
  change ((-(B.b.rank * c) : ℝ) : EReal) ≤ (A.b.tensor B.b).d (x.tensor ⊤)
  rw [Bundle.d_tensor h.rat B.b.rational_top,
    B.b.d_top, B.neutral.deg, EReal.coe_zero, zero_mul, add_zero,
    show R.rank (⊤ : B.Cut).obj = _ from B.rk_top,
    mul_comm B.b.rank c, ← neg_mul, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_right h (EReal.coe_nonneg.mpr B.pos.le)

end Reg.Pays

namespace TaxKit

variable (k : TaxKit v T) (w : Wheel ι Z)
include k
open BS

lemma spin_pad (B : Reg R) (x : ι → A.Cut) :
    (BS.ind (w.spin (fun i => (⊤ : B.Cut) ⊗ₓ x i))).tax v T =
      (BS.ind (w.spin x)).tax v T := by
  rw [← w.steer_ind, ← w.steer_ind]
  simp_rw [← ind_left, w.steer_left, k.mv, k.pad]

lemma spin_turn (e : Link A B) (x : ι → A.Cut) :
    (BS.ind (w.spin (fun i => e.iso.hom.push (x i)) (A := B))).tax v T =
      (BS.ind (w.spin x)).tax v T := by
  rw [← w.steer_ind, ← w.steer_ind]
  simp_rw [← mv_ind, w.steer_mv, k.mv]

end TaxKit
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
