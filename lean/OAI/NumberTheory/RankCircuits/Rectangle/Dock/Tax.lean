/- Changed for OAI.NumberTheory.EllipticRank: geometric layer Station→Params -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Post
public import OAI.NumberTheory.RankCircuits.Rectangle.Permit
import OAI.Algebra.Order.MultiplicationBounds

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable (z : Params) {p : HPrime}

/-- Local integrality with twists compensated. -/
@[internal] def Tax (a b : Mode) (A : z.localMat p) :=
  z.OkLocal (z.vertical p (z.powMat p (a.shift - b.shift)) * A)

lemma OK.integralMsg {z A} (h : OK z A) (p) : z.OkLocal (z.vertical p A) :=
  z.okLocal_vertical.mpr (h.integralAt p)

lemma integralMsg_one (p) : z.OkLocal (p := p) 1 :=
  z.vertical_one p ▸ z.ok_one.integralMsg p

variable {a b d : Mode} {A B : z.localMat p}
open IsUltrametricDist

lemma integralMsg_add (h : z.OkLocal A) (k : z.OkLocal B) : z.OkLocal (A+B) := by
  standardize with h k; intro v σ i j
  simp only [Pi.add_apply, Matrix.add_apply,map_add]
  exact (norm_add_le_max ..).trans (max_le (h ..) (k ..))

lemma integralMsg_mul (h : z.OkLocal A) (k : z.OkLocal B) : z.OkLocal (A*B) := by
  zstd z with h k
  intro v σ i j
  dsimp
  simp only [Matrix.mul_apply,map_sum,map_mul]
  refine norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty (fun t _ => ?_)
  rw [norm_mul]
  exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (h ..) (norm_nonneg _) (k ..)

lemma mulmsg_assoc (A B C : z.localMat p) : (A*B)*C = A*(B*C) := by
  zstd z; exact mul_assoc ..

lemma tax_zero (a b) : z.Tax (p := p) a b 0 := by zstd z; simp

lemma tax_ok (h : z.OkLocal A) (l : b.shift ≤ a.shift) : z.Tax a b A := by
  obtain ⟨e,t⟩ : ∃ e : ℕˢ, a.shift - b.shift = e := by
    standardize with l; exact ⟨_,(Int.toNat_of_nonneg (sub_nonneg.mpr l)).symm⟩
  rw [Tax,t]
  exact z.integralMsg_mul ((z.ok_powMat p e).integralMsg p) h

lemma tax_twist (a e) : z.Tax a (a.twist e) (z.vertical p (z.powMat p e)) := by
  rw [Tax,← vertical_mul,← z.powMat_add,Mode.shift_twist,show a.shift - (a.shift + e) + e = 0
      by standardize; omega,powMat_zero,vertical_one]
  exact z.integralMsg_one p

variable {z}

lemma Tax.add (h : z.Tax a b A) (k : z.Tax a b B) : z.Tax a b (A+B) := by
  have dist (X : z.localMat p) : X*(A+B) = X*A + X*B := by zstd z; exact mul_add ..
  rw [Tax,dist]; exact z.integralMsg_add h k

lemma Tax.neg (h : z.Tax a b A) : z.Tax a b (-A) := by
  have d (X : z.localMat p) : X*(-A) = -(X*A) := by zstd z; exact mul_neg _ _
  have n (X : z.localMat p) : z.OkLocal X → z.OkLocal (-X) := by standardize; simp
  rw [Tax,d]; exact n _ h

lemma Tax.mul (h : z.Tax b d A) (k : z.Tax a b B) : z.Tax a d (A*B) := by
  rw [Tax,show a.shift - d.shift = b.shift - d.shift + (a.shift - b.shift) by
        standardize; omega,
      powMat_add, vertical_mul, z.mulmsg_assoc, ← z.mulmsg_assoc _ A _, z.powComm _ A,
      z.mulmsg_assoc A, ← z.mulmsg_assoc]
  exact z.integralMsg_mul h k

end Params
end OAI.NumberTheory.RankCircuits.Square
