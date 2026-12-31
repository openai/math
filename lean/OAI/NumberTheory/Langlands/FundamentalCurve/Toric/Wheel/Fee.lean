module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wheel.Vibrant
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.DueTensor
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.Finset.Direct
import OAI.NumberTheory.Langlands.SatTensor

/-!
# Sector fee: lifting the spun cut plus paying for the fibers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Compatible R]
variable {ι : Type} [Fintype ι] [Nonempty ι]
variable {Z A B : Reg R} {v : R.Place} {T : ℝ}

namespace Wheel

open Langlands

variable (w : Wheel ι Z)

def sumDeg (x : ι → A.Cut) := ∑ i, rk (w.spoke i) * (A.b.d (x i)).toReal

def fee (v : R.Place) (T : ℝ) (x : ι → A.Cut) :=
  dueMin v T (Z ⊗ᵣ A).b (sp v T (Z ⊗ᵣ A).b (w.spin x)) - 2 * w.sumDeg x

structure OpenFor (v : R.Place) (T : ℝ) : Prop extends Period v T where
  vib : w.Vibrant v T
  rat i : Z.b.Rational (w.spoke i)

structure Fund (v : R.Place) (T : ℝ) (x : ι → A.Cut) (c : ℝ) : Prop where
  rat i : A.b.Rational (x i)
  bound : w.fee v T x ≤ Z.b.rank * c

omit [Nonempty ι] in
theorem due_le_fee (v : R.Place) (T : ℝ) (x : ι → A.Cut) :
    dueMin v T (Z ⊗ᵣ A).b (sp v T (Z ⊗ᵣ A).b (w.spin x)) ≤ w.fee v T x :=
  (le_sub_self_iff _).mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (rk_nonneg _)
      (EReal.toReal_nonpos (A.neutral.nonpos _))))

theorem deg_tensor {x : A.Cut} {y : B.Cut} (hx : A.b.Rational x) (hy : B.b.Rational y) :
    ((A ⊗ᵣ B).b.d (x.tensor y)).toReal =
      rk x * (B.b.d y).toReal + rk y * (A.b.d x).toReal := by
  change ((A.b.tensor B.b).d _).toReal = _
  rw [Bundle.d_tensor hx hy, hx.d_eq, hy.d_eq, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe,
    add_comm, mul_comm, mul_comm _ (R.rank _)]
  rfl

variable [v.canSpec.Good]
section
variable (p : Period v T)
include p

omit [Compatible R] in
private theorem rs (x y : A.Cut) :
    rdist (sp v T A.b (x ⊔ y)) (sp v T A.b x ⊔ sp v T A.b y) =
      v.canSpec.excess (-T) 0 A.b x y := by
  rw [rdist_comm, rdist_of_le, p.rk_sp, Specialization.excess_eq, p.width, p.len]
  · rfl
  · exact (v.canSpec.sp_mono _ _ _).le_map_sup x y

omit [Compatible R] in
private theorem ri (x y : A.Cut) :
    rdist (sp v T A.b (x ⊓ y)) (sp v T A.b x ⊓ sp v T A.b y) =
      v.canSpec.excess (-T) 0 A.b x y := by
  rw [rdist_of_le, p.rk_sp, Specialization.excess, p.len, p.width]
  · rfl
  · exact (v.canSpec.sp_mono _ _ _).map_inf_le x y

theorem excess_spin (h : w.Vibrant v T) (x y : ι → A.Cut) :
    v.canSpec.excess (-T) 0 (Z ⊗ᵣ A).b (w.spin x) (w.spin y) =
      ∑ i, v.canSpec.excess (-T) 0 (Z ⊗ᵣ A).b
        ((w.spoke i).tensor (x i)) ((w.spoke i).tensor (y i)) := by
  rw [← rs p, ← w.spin_sup, h.sp_spin p, h.sp_spin p, h.sp_spin p,
    ← Finset.sup_sup, (h.independent p A).rdist_sup]
  · simp only [Pi.sup_apply, Sb.tensor_sup, rs p]
  · exact fun _ _ => v.canSpec.sp_mono _ _ _ (Sb.tensor_mono le_rfl le_top)
  · exact fun _ _ => sup_le (v.canSpec.sp_mono _ _ _ (Sb.tensor_mono le_rfl le_top))
      (v.canSpec.sp_mono _ _ _ (Sb.tensor_mono le_rfl le_top))

end

omit [Compatible R] in
private theorem inf_same (z : Z.Cut) (x y : A.Cut) :
    z.tensor x ⊓ z.tensor y = z.tensor (x ⊓ y) := by
  simp only [← Sb.rect_eq_tensor, IndepPair.rect_inf_rect, inf_idem]


variable [Excess R]

/-- Excess is bounded by a fiber degree slack. The spoke
degree, potentially enormous, cancels exactly. -/
theorem excess_tensor (p : Period v T)
    {z : Z.Cut} {x y : A.Cut} (hz : Z.b.Rational z)
    (hx : A.b.Rational x) (hy : A.b.Rational y) :
    v.canSpec.excess (-T) 0 (Z ⊗ᵣ A).b (z.tensor x) (z.tensor y) ≤
      rk z * (A.b.d (x ⊔ y)).toReal + rk z * (A.b.d (x ⊓ y)).toReal -
        rk z * (A.b.d x).toReal - rk z * (A.b.d y).toReal := by
  have h := p.excess_le (A := (Z ⊗ᵣ A).b) (B := (Z ⊗ᵣ A).b) (aid _)
    (hz.tensor hx) (hz.tensor hy)
  rw [Specialization.excessMap_aid, Bundle.map_aid, Mor.aid_push, Mor.aid_pull,
    ← Sb.tensor_sup, inf_same, deg_tensor hz (hx.sup hy), deg_tensor hz (hx.inf hy),
    deg_tensor hz hx, deg_tensor hz hy] at h
  have k := congrArg (· * (Z.b.d z).toReal) (rk_sup_add_rk_inf x y)
  linarith only [h,k]


namespace OpenFor

variable {w} (p : w.OpenFor v T)
include p

theorem sort {x y : ι → A.Cut} (hx : ∀ i, A.b.Rational (x i))
    (hy : ∀ i, A.b.Rational (y i)) :
    w.fee v T (fun i => x i ⊔ y i) + w.fee v T (fun i => x i ⊓ y i) ≤
      w.fee v T x + w.fee v T y := by
  have h : v.canSpec.excess (-T) 0 (Z ⊗ᵣ A).b (w.spin x) (w.spin y) ≤
      w.sumDeg (fun i => x i ⊔ y i) + w.sumDeg (fun i => x i ⊓ y i) -
        w.sumDeg x - w.sumDeg y := by
    rw [w.excess_spin p.toPeriod p.vib]
    simp only [sumDeg, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => excess_tensor p.toPeriod (p.rat i) (hx i) (hy i)
  unfold fee
  rw [w.spin_sup, w.spin_inf]
  have n := (Z ⊗ᵣ A).neutral
  let s := sp v T (Z ⊗ᵣ A).b
  have k := p.toPeriod.dueMin_sort n (s (w.spin x)) (s (w.spin y))
  have a := p.toPeriod.dueMin_lip n (s (w.spin x ⊔ w.spin y))
    (s (w.spin x) ⊔ s (w.spin y))
  have b := p.toPeriod.dueMin_lip n (s (w.spin x ⊓ w.spin y))
    (s (w.spin x) ⊓ s (w.spin y))
  unfold s at k a b
  rw [rs p.toPeriod] at a
  rw [ri p.toPeriod] at b
  linarith only [h,k,a,b]

end OpenFor
end Wheel
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
