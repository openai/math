module

public import OAI.NumberTheory.Langlands.VReg
public import OAI.NumberTheory.Langlands.CAT0ParallelSet
import Mathlib.Tactic.Linarith

/-!
# Orthogonal summands as independent flats

In a CAT(0) cone, a `SplitBook` positive/negative pair on an idempotent gives
a line. Mutually orthogonal idempotents give orthogonal lines in a common flat
(viewed via transverse slices), with sums given by cone addition.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.SplitBook

open Langlands

variable {R S : Type*} [NonUnitalRing R] [MetricSpace S] [Zero S]
  {p q x y : R} (P : SplitBook R S)

/-- Exchange positive and negative. -/
def op : SplitBook Rᵐᵒᵖ S where
  pos x := P.neg x.unop
  neg x := P.pos x.unop
  rk x := P.rk x.unop
  pos_norm hx := P.neg_norm hx.unop
  neg_norm hx := P.pos_norm hx.unop
  rk_add hp hq hpq hqp := P.rk_add hp.unop hq.unop (congrArg MulOpposite.unop hqp)
    (congrArg MulOpposite.unop hpq)
  dual_pair h k := by
    rw [add_comm (P.rk ..), pairing_comm]
    exact P.dual_pair (mul_mul_unop k) (mul_mul_unop h)
  disj_pair hx hy h := by
    rw [pairing_comm]
    exact P.disj_pair hy.unop hx.unop (congrArg MulOpposite.unop h)
  pos_le_pair hx hy hz h k := by
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := k
    exact P.neg_le_pair hx.unop hy.unop hz.unop
      ⟨a.unop, congrArg MulOpposite.unop ha⟩ ⟨b.unop, congrArg MulOpposite.unop hb⟩
  neg_le_pair hx hy hz h k := by
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := k
    exact P.pos_le_pair hx.unop hy.unop hz.unop
      ⟨a.unop, congrArg MulOpposite.unop ha⟩ ⟨b.unop, congrArg MulOpposite.unop hb⟩

@[simp] lemma op_pos (x) : P.op.pos x = P.neg x.unop := rfl

@[simp] lemma op_neg (x) : P.op.neg x = P.pos x.unop := rfl

@[simp] lemma op_rk (x) : P.op.rk x = P.rk x.unop := rfl

lemma pos_self (hx : VReg x) : pairing (P.pos x) (P.pos x) = P.rk x := by
  rw [pairing_self, P.pos_norm hx]

lemma neg_self (hx : VReg x) : pairing (P.neg x) (P.neg x) = P.rk x := P.op.pos_self hx.op

lemma rk_nonneg (hx : VReg x) : 0 ≤ P.rk x := (P.pos_norm hx).symm ▸ sq_nonneg _

@[simp] lemma rk_zero : P.rk 0 = 0 := by
  have h := P.rk_add .zero .zero (zero_mul _) (zero_mul _)
  rwa [zero_add, left_eq_add] at h

@[simp] lemma pos_zero : P.pos 0 = 0 := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, P.pos_norm .zero, P.rk_zero]

@[simp] lemma neg_zero : P.neg 0 = 0 := P.op.pos_zero

lemma pos_pair_nonneg (hx : VReg x) (hy : VReg y) : 0 ≤ pairing (P.pos x) (P.pos y) :=
  P.rk_zero ▸ P.pos_le_pair hx hy .zero ⟨0, mul_zero _⟩ ⟨0, mul_zero _⟩

lemma neg_pair_nonneg (hx : VReg x) (hy : VReg y) : 0 ≤ pairing (P.neg x) (P.neg y) :=
  P.op.pos_pair_nonneg hx.op hy.op

variable [CAT0Cone S]

lemma dual (h : x * y * x = x) (k : y * x * y = y) : ConeOpposite (P.pos x) (P.neg y) := by
  rw [ConeOpposite, ← dist_eq_zero, ← sq_eq_zero_iff, ← pairing_self, pairing_coneAdd_self,
    P.pos_self ⟨_, h⟩, P.neg_self ⟨_, k⟩]
  exact P.dual_pair h k

lemma opposite (hp : IsIdempotentElem p) : ConeOpposite (P.pos p) (P.neg p) :=
  have h : p * p * p = p := by rw [hp.eq, hp.eq]
  P.dual h h

lemma rk_dual (h : x * y * x = x) (k : y * x * y = y) : P.rk x = P.rk y := by
  rw [← P.pos_self ⟨_, h⟩, ← P.neg_self ⟨_, k⟩, (P.dual h k).pairing_self_eq]

lemma pos_transverse_of (hx : VReg x) (hy : VReg y)
    (ho : ConeOpposite (P.pos x) (P.neg y)) {z : R} (hz : VReg z) (h : y * z = 0) :
    ConeTransverse (P.pos x) (P.neg y) (P.pos z) := by
  have h₁ := P.pos_pair_nonneg hz hx
  have h₂ := P.disj_pair hz hy h
  have h₃ := ho.sum_le (P.pos z)
  exact ⟨ho, by linarith, by linarith⟩

lemma neg_transverse_of (hx : VReg x) (hy : VReg y)
    (ho : ConeOpposite (P.pos x) (P.neg y)) {z : R} (hz : VReg z) (h : z * x = 0) :
    ConeTransverse (P.pos x) (P.neg y) (P.neg z) :=
  (P.op.pos_transverse_of hy.op hx.op ho.symm hz.op (congrArg MulOpposite.op h)).symm

lemma pos_transverse (hp : IsIdempotentElem p) (hx : VReg x) (h : p * x = 0) :
    ConeTransverse (P.pos p) (P.neg p) (P.pos x) :=
  P.pos_transverse_of hp.vreg hp.vreg (P.opposite hp) hx h

lemma neg_transverse (hp : IsIdempotentElem p) (hx : VReg x) (h : x * p = 0) :
    ConeTransverse (P.pos p) (P.neg p) (P.neg x) :=
  P.neg_transverse_of hp.vreg hp.vreg (P.opposite hp) hx h

lemma pos_add (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : p * q = 0) (hqp : q * p = 0) :
    P.pos (p + q) = coneAdd (P.pos p) (P.pos q) := by
  have hv := (hp.add_of_orth hq hpq hqp).vreg
  have ho := (P.pos_transverse hq hp.vreg hqp).left
  apply eq_coneAdd
  · rw [ho, add_zero, P.pos_self hp.vreg]
    exact P.pos_le_pair hv hp.vreg hp.vreg ⟨p, by rw [add_mul, hqp, add_zero, hp.eq]⟩ ⟨p, hp⟩
  · rw [ho, zero_add, P.pos_self hq.vreg]
    exact P.pos_le_pair hv hq.vreg hq.vreg ⟨q, by rw [add_mul, hpq, zero_add, hq.eq]⟩ ⟨q, hq⟩
  · rw [ho, mul_zero, add_zero, P.pos_self hp.vreg, P.pos_self hq.vreg, P.pos_self hv,
      P.rk_add hp hq hpq hqp]

lemma neg_add (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : p * q = 0) (hqp : q * p = 0) :
    P.neg (p + q) = coneAdd (P.neg p) (P.neg q) :=
  P.op.pos_add hp.op hq.op (congrArg MulOpposite.op hqp) (congrArg MulOpposite.op hpq)

end OAI.NumberTheory.Langlands.SplitBook
