module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wheel.Fee
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.TaxKit.Tax
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor

/-!
# Budget rules on sector fees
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
variable (w : Wheel ι Z)

omit [Compatible R] in
theorem spoke_sum : ∑ i, rk (w.spoke i) = Z.b.rank := by
  simp only [w.mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

variable {w} {x y : ι → A.Cut} {a b c : ℝ}

omit [Nonempty ι] in
theorem Fund.mono (h : w.Fund v T x a) (k : a ≤ b) : w.Fund v T x b :=
  ⟨h.rat, h.bound.trans (mul_le_mul_of_nonneg_left k Z.pos.le)⟩

theorem fund_of_due
    (h : ∀ i, ((-a : ℝ) : EReal) ≤ A.b.d (x i))
    (k : dueMin v T (Z ⊗ᵣ A).b (sp v T (Z ⊗ᵣ A).b (w.spin x)) ≤ Z.b.rank * b) :
    w.Fund v T x (b + 2 * a) := by
  refine ⟨fun i => Bundle.d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le (h i)).ne', ?_⟩
  have : Z.b.rank * -a ≤ w.sumDeg x := by
    rw [← w.spoke_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (rk_nonneg _)
    simpa using EReal.toReal_le_toReal (h i) (EReal.coe_ne_bot _) (A.b.d_ne_top _)
  unfold fee
  linarith

namespace OpenFor

variable (p : w.OpenFor v T)
include p

theorem fund_tax (kit : TaxKit v T)
    (h : ∀ i, ((-a : ℝ) : EReal) ≤ A.b.d (x i))
    (k : (BS.ind (w.spin x)).tax v T ≤ b) :
    w.Fund v T x (b * T * A.b.rank + 2 * a) := by
  apply fund_of_due h
  rw [kit.ind, div_le_iff₀ (mul_pos p.pos (Z ⊗ᵣ A).pos), Reg.rank_tensor] at k
  exact k.trans_eq (by ring)

variable [v.canSpec.Good]

theorem const {x : A.Cut} (h : ((-a : ℝ) : EReal) ≤ A.b.d x) :
    w.Fund v T (fun _ => x) (4 * a) := by
  rw [show 4 * a = 2 * a + 2 * a by ring]
  apply fund_of_due (fun _ => h)
  rw [spin_const]
  change dueMin _ _ (Z.b.tensor A.b) (v.canSpec.sp _ _ (Z.b.tensor A.b) _) ≤ _
  rw [Specialization.sp_rgt, p.toPeriod.dueMin_rgt Z.neutral A.neutral]
  refine mul_le_mul_of_nonneg_left ?_ Z.pos.le
  have rat : A.b.Rational x :=
    Bundle.d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le h).ne'
  apply (p.toPeriod.dueMin_sp_le A.neutral rat).trans
  rw [rat.d_eq, EReal.coe_le_coe_iff] at h
  rw [rat.d_eq, EReal.toReal_coe]
  linarith

omit [v.canSpec.Good] [Nonempty ι] in
theorem nonneg (x : ι → A.Cut) : 0 ≤ w.fee v T x :=
  (p.toPeriod.dueMin_nonneg (Z ⊗ᵣ A).neutral _).trans (w.due_le_fee ..)

variable [Excess R]

theorem sup (h : w.Fund v T x a) (k : w.Fund v T y b) :
    w.Fund v T (fun i => x i ⊔ y i) (a+b) := by
  refine ⟨fun i => (h.rat i).sup (k.rat i),?_⟩
  rw [mul_add]
  exact le_trans (le_add_of_nonneg_right (p.nonneg _))
    ((p.sort h.rat k.rat).trans (add_le_add h.bound k.bound))

theorem finset_sup {κ : Type*} (s : Finset κ) (z : κ → ι → A.Cut)
    (h : ∀ j, w.Fund v T (z j) a) :
    w.Fund v T (fun i => s.sup (fun j => z j i)) (s.card * a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using p.const (a := 0) (x := (⊥ : A.Cut)) (by simp)
  | @insert j s hj ih =>
    simp only [Finset.sup_insert, Finset.card_insert_of_notMem hj]
    exact (p.sup (h j) ih).mono (by push_cast; linarith)

theorem inf (h : w.Fund v T x a) (k : w.Fund v T y b) :
    w.Fund v T (fun i => x i ⊓ y i) (a+b) := by
  refine ⟨fun i => (h.rat i).inf (k.rat i),?_⟩
  rw [mul_add]
  exact le_trans (le_add_of_nonneg_left (p.nonneg _))
    ((p.sort h.rat k.rat).trans (add_le_add h.bound k.bound))

theorem finset_inf {κ : Type*} (s : Finset κ) (z : κ → ι → A.Cut)
    (h : ∀ j, w.Fund v T (z j) a) :
    w.Fund v T (fun i => s.inf (fun j => z j i)) (s.card * a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using p.const (a := 0) (x := (⊤ : A.Cut)) (by simp [A.neutral.deg])
  | @insert j s hj ih =>
    simp only [Finset.inf_insert, Finset.card_insert_of_notMem hj]
    exact (p.inf (h j) ih).mono (by push_cast; linarith)

end OpenFor
end Wheel
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
