module

public import OAI.NumberTheory.Langlands.SplitBook.SplitBasic
public import OAI.NumberTheory.Langlands.SplitBook.SplitEq

/-!
# Commuting idempotents

Signed directions of commuting idempotents lie in flat position.
We streamline calculations for the cases of orthogonal and nested
idempotents. No need for jointly commuting families here.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Langlands

variable {R S : Type*} [NonUnitalRing R] {p q r : R}

/-- Mutually orthogonal idempotents. -/
structure OrthIdem (p q : R) : Prop where
  left : IsIdempotentElem p
  right : IsIdempotentElem q
  mul : p * q = 0
  rev : q * p = 0

/-- Nested idempotents (smaller, larger). -/
structure SubIdem (p q : R) : Prop where
  left : IsIdempotentElem p
  right : IsIdempotentElem q
  mul : p * q = p
  rev : q * p = p

namespace OrthIdem

lemma symm (h : OrthIdem p q) : OrthIdem q p :=
  ⟨h.right, h.left, h.rev, h.mul⟩

lemma zero (hp : IsIdempotentElem p) : OrthIdem 0 p :=
  ⟨.zero, hp, zero_mul _, mul_zero _⟩

lemma commute (h : OrthIdem p q) : Commute p q :=
  h.mul.trans h.rev.symm

lemma add (h : OrthIdem p q) : IsIdempotentElem (p + q) :=
  h.left.add_of_orth h.right h.mul h.rev

lemma subLeft (h : OrthIdem p q) : SubIdem p (p + q) :=
  ⟨h.left, h.add, by rw [mul_add, h.left.eq, h.mul, add_zero],
    by rw [add_mul, h.left.eq, h.rev, add_zero]⟩

lemma of_sub (h : OrthIdem q r) (hp : SubIdem p q) : OrthIdem p r :=
  ⟨hp.left, h.right, by rw [← hp.mul, mul_assoc, h.mul, mul_zero],
    by rw [← hp.rev, ← mul_assoc, h.rev, zero_mul]⟩

lemma add_left (h : OrthIdem p q) (hp : OrthIdem p r) (hq : OrthIdem q r) :
    OrthIdem (p + q) r :=
  ⟨h.add, hp.right, by rw [add_mul, hp.mul, hq.mul, add_zero],
    by rw [mul_add, hp.rev, hq.rev, add_zero]⟩

lemma map {F : Type*} [NonUnitalRing S] [FunLike F R S] [NonUnitalRingHomClass F R S]
    (h : OrthIdem p q) (f : F) : OrthIdem (f p) (f q) :=
  ⟨h.left.map _, h.right.map _, by rw [← map_mul, h.mul, map_zero],
    by rw [← map_mul, h.rev, map_zero]⟩

lemma add_sub (h : OrthIdem p q) (hp : SubIdem p r) (hq : SubIdem q r) : SubIdem (p + q) r :=
  ⟨h.add, hp.right, by rw [add_mul, hp.mul, hq.mul], by rw [mul_add, hp.rev, hq.rev]⟩

end OrthIdem

namespace SubIdem

lemma zero (hp : IsIdempotentElem p) : SubIdem 0 p :=
  ⟨.zero, hp, zero_mul _, mul_zero _⟩

lemma refl (hp : IsIdempotentElem p) : SubIdem p p :=
  ⟨hp, hp, hp, hp⟩

lemma one {T : Type*} [Ring T] {e : T} (he : IsIdempotentElem e) :
    SubIdem e 1 := ⟨he, .one, mul_one _, one_mul _⟩

lemma trans (h : SubIdem p q) (h' : SubIdem q r) : SubIdem p r :=
  ⟨h.left, h'.right, by rw [← h.mul, mul_assoc, h'.mul],
    by rw [← h.rev, ← mul_assoc, h'.rev]⟩

lemma commute (h : SubIdem p q) : Commute p q :=
  h.mul.trans h.rev.symm

lemma sub (h : SubIdem p q) : IsIdempotentElem (q - p) :=
  h.left.sub h.right h.mul h.rev

lemma orth (h : SubIdem p q) : OrthIdem p (q - p) :=
  ⟨h.left, h.sub, by rw [mul_sub, h.mul, h.left.eq, sub_self],
    by rw [sub_mul, h.rev, h.left.eq, sub_self]⟩

lemma op (h : SubIdem p q) : SubIdem (MulOpposite.op p) (MulOpposite.op q) :=
  ⟨h.left.op, h.right.op, congrArg _ h.rev, congrArg _ h.mul⟩

lemma map {F : Type*} [NonUnitalRing S] [FunLike F R S] [NonUnitalRingHomClass F R S]
    (h : SubIdem p q) (f : F) : SubIdem (f p) (f q) :=
  ⟨h.left.map _, h.right.map _, by rw [← map_mul, h.mul], by rw [← map_mul, h.rev]⟩

end SubIdem

variable [MetricSpace S] [Zero S]

namespace SplitBook

variable (P : SplitBook R S)

lemma rk_orth (h : OrthIdem p q) : P.rk (p + q) = P.rk p + P.rk q :=
  P.rk_add h.left h.right h.mul h.rev

lemma rk_sub (h : SubIdem p q) : P.rk (q - p) = P.rk q - P.rk p := by
  rw [eq_sub_iff_add_eq, ← P.rk_orth h.orth.symm, sub_add_cancel]

lemma rk_le_of_sub (h : SubIdem p q) : P.rk p ≤ P.rk q := by
  rw [← sub_nonneg, ← P.rk_sub h]
  exact P.rk_nonneg h.sub.vreg

/-- Cyclic shift when cut out by a partial inverse. -/
lemma rk_shift {x y : R} (h : x * y * x = x) : P.rk (x * y) = P.rk (y * x) := by
  have hx : VReg x := ⟨_, h⟩
  have hl := (mul_idem_left h).vreg
  have hr := (mul_idem_right h).vreg
  calc P.rk (x * y)
    _ = P.rk x := by
      rw [← P.pos_norm hl, P.pos_eq_of_mul hl hx ⟨_, h⟩ ⟨_, rfl⟩, P.pos_norm hx]
    _ = P.rk (y * x) := by
      rw [← P.neg_norm hx, P.neg_eq_of_mul hx hr ⟨_, rfl⟩
        ⟨x, by rw [← mul_assoc, h]⟩, P.neg_norm hr]

variable [CAT0Cone S]

lemma pos_orth (h : OrthIdem p q) : P.pos (p + q) = coneAdd (P.pos p) (P.pos q) :=
  P.pos_add h.left h.right h.mul h.rev

lemma neg_orth (h : OrthIdem p q) : P.neg (p + q) = coneAdd (P.neg p) (P.neg q) :=
  P.neg_add h.left h.right h.mul h.rev

lemma neg_sub (h : SubIdem p q) : coneAdd (P.neg q) (P.pos p) = P.neg (q - p) := by
  nth_rw 1 [← sub_add_cancel q p]
  rw [P.neg_orth h.orth.symm]
  exact (P.neg_transverse h.left h.sub.vreg h.orth.rev).symm.parallel.cancel

lemma pos_sub (h : SubIdem p q) : coneAdd (P.pos q) (P.neg p) = P.pos (q - p) :=
  P.op.neg_sub h.op

private lemma pos_parallel_sub (h : SubIdem q p) :
    ConeParallel (P.pos p) (P.neg p) (P.pos q) := by
  constructor
  · exact P.opposite h.right
  rw [pairing_comm, pairing_comm _ (P.neg p)]
  have ha := (P.pos_transverse h.left h.sub.vreg h.orth.mul)
  have hb := (P.neg_transverse h.left h.sub.vreg h.orth.rev)
  rw [← sub_add_cancel p q, P.pos_orth h.orth.symm, P.neg_orth h.orth.symm,
    ha.parallel.pairing_add ha.opp.parallel_left, hb.parallel.pairing_add hb.opp.parallel_right,
    ha.left, hb.left, zero_add, zero_add, pairing_comm (P.neg q), ha.opp.pairing_eq, add_neg_cancel]

lemma pos_parallel (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (h : p * q = q * p) :
    ConeParallel (P.pos p) (P.neg p) (P.pos q) := by
  have pa : p * (p * q) = p * q := by rw [← mul_assoc, hp.eq]
  have ap : p * q * p = p * q := by rw [h, mul_assoc, hp.eq]
  have aq : p * q * q = p * q := by rw [mul_assoc, hq.eq]
  have qa : q * (p * q) = p * q := by rw [h, ← mul_assoc, hq.eq]
  have ha : IsIdempotentElem (p * q) := by rw [IsIdempotentElem, ← mul_assoc, ap, aq]
  have hs : SubIdem (p * q) q := ⟨ha, hq, aq, qa⟩
  rw [← sub_add_cancel q (p * q), P.pos_orth hs.orth.symm]
  exact (P.pos_transverse hp hs.sub.vreg (by rw [mul_sub, pa, sub_self])).parallel.add
    (P.pos_parallel_sub ⟨ha, hp, ap, pa⟩)

lemma neg_parallel (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (h : p * q = q * p) :
    ConeParallel (P.pos p) (P.neg p) (P.neg q) :=
  (P.op.pos_parallel hp.op hq.op (congrArg MulOpposite.op h.symm)).symm

end SplitBook

end OAI.NumberTheory.Langlands
