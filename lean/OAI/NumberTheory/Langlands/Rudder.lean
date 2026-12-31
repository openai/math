module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Board.Crosswind
public import OAI.NumberTheory.Langlands.SplitCommute
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Packing

/-!
# Blocks for the initial pairing charges
-/

@[expose] public section

open OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.SplitBook
variable {R S : Type*} [NonUnitalRing R] [MetricSpace S] [Zero S] [CAT0Cone S]
  (P : SplitBook R S) {a b u : R}

lemma sub_charge (ha : SubIdem a u) : -P.rk a ≤ pairing (P.pos u) (P.neg a) := by
  have h := pairing_coneAdd_ge (P.pos a) (P.pos (u-a)) (P.neg a)
  rw [← P.pos_orth ha.orth, add_sub_cancel, (P.opposite ha.left).pairing_eq,
    P.pos_self ha.left.vreg] at h
  exact le_trans
    (le_add_of_nonneg_right <| P.disj_pair ha.sub.vreg ha.left.vreg ha.orth.mul) h

private lemma sub_flip (ha : SubIdem a u) : SubIdem (u-a) u where
  left := ha.sub
  right := ha.right
  mul := by rw [sub_mul, ha.right.eq, ha.mul]
  rev := by rw [mul_sub, ha.right.eq, ha.rev]

private lemma cross_charge (ha : SubIdem a u) (hb : SubIdem b u) :
    -P.rk a ≤ pairing (P.pos b) (P.neg a) := by
  have h := pairing_coneAdd_ge (P.pos u) (P.neg (u-b)) (P.neg a)
  rw [P.pos_sub (sub_flip hb), sub_sub_cancel] at h
  exact le_trans ((P.sub_charge ha).trans
    (le_add_of_nonneg_right <| P.neg_pair_nonneg hb.sub.vreg ha.left.vreg)) h

lemma cross_overlap (ha : SubIdem a u) (hb : SubIdem b u) :
    P.rk a + P.rk b - P.rk u ≤ pairing (P.pos a) (P.pos b) := by
  have h := pairing_coneAdd_ge (P.pos u) (P.neg (u-a)) (P.pos b)
  rw [P.pos_sub (sub_flip ha), sub_sub_cancel, pairing_comm (P.neg _)] at h
  have k := P.cross_charge (sub_flip ha) hb
  rw [P.rk_sub ha] at k
  linarith only [h, k, P.pos_le_pair ha.right.vreg hb.left.vreg hb.left.vreg
    ⟨b, hb.rev⟩ ⟨b, hb.left⟩]

end OAI.NumberTheory.Langlands.SplitBook

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Board

open Langlands.PageMatrix
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]
  {B : Blocks p} {t : Run} {J : ℕ} {ρ : Reel}
  (D : Board A B t J ρ) (r : Rules p A) (i : Fin B.r)

def xCut := paste (B.ix J) (B.ix J) (diagConst (D.pref t.xBits))

def wingOp (Q : ℕ → Matrix B.U B.Y A) :=
  D.pad + paste (B.iy J) (B.iu J) (D.col (fun n _ => Q n))

lemma windWing (l Q) :
    D.cap l (B.ix J) (fun n _ => Q n)
      (fun n m => Q n * r.row i (ρ.shift l n * ρ.label n m)) =
    (D.read l).pos ((1 + D.breeze r i l) * D.wingOp Q) := by
  unfold cap
  rw [add_mul, one_mul, wingOp, breeze, mul_add]
  congr 1
  rw [block_eq, block_eq, D.pad_paste, (B.apart_yu J).paste_mul, zero_add,
    paste_mul, D.col_mul (fun n _ => Q n)]

lemma pad_wing (Q) : D.pad * D.wingOp Q = D.pad := by
  rw [wingOp, mul_add, D.pad_idem.eq, pad_paste, (B.apart_uy J).paste_mul, add_zero]

lemma wing_pad (Q) : D.wingOp Q * D.pad = D.wingOp Q := by
  rw [wingOp, add_mul, D.pad_idem.eq, pad_paste, paste_mul, Matrix.mul_one]

lemma wing_idem (Q) : IsIdempotentElem (D.wingOp Q) := by
  rw [IsIdempotentElem]
  conv_lhs => lhs; rw [← D.wing_pad]
  rw [mul_assoc, D.pad_wing, D.wing_pad]

lemma full_breeze (l) : D.fullX * D.breeze r i l = D.breeze r i l := by
  rw [fullX, breeze, paste_mul, Matrix.one_mul]

lemma breeze_full (l) : D.breeze r i l * D.fullX = 0 := (B.apart_yx J).paste_mul ..

lemma breeze_pad (l) : (1 + D.breeze r i l) * D.pad = D.pad := by
  rw [add_mul, one_mul, pad_paste, breeze, (B.apart_yu J).paste_mul, add_zero]

lemma breeze_inv (l) : (1 + D.breeze r i l) * (1 - D.breeze r i l) = 1 := by
  rw [mul_sub, mul_one, add_mul, one_mul, breeze, (B.apart_yx J).paste_mul, add_zero,
    add_sub_cancel_right]

lemma full_idem : IsIdempotentElem D.fullX := paste_idem _ .one

namespace Exterior
variable {D} {f g : B.Sq J D.R}
lemma orth (e : D.Exterior f) : OrthIdem D.fullX f :=
  ⟨D.full_idem, e.idem, e.left, e.right⟩

lemma kills (e : D.Exterior f) (l) : f * D.breeze r i l = 0 := by
  rw [← D.full_breeze, ← mul_assoc, e.right, zero_mul]

lemma blows (e : D.Exterior f) (l) : f * (1 + D.breeze r i l) = f := by
  rw [mul_add, mul_one, e.kills, add_zero]

lemma blown_idem (e : D.Exterior f) (l) :
    IsIdempotentElem ((1 + D.breeze r i l) * f) := by
  rw [IsIdempotentElem, mul_assoc, ← mul_assoc f, e.blows, e.idem.eq]

lemma blown_rk (e : D.Exterior f) (l) :
    (D.read l).rk ((1 + D.breeze r i l) * f) = (D.read l).rk f :=
  (D.read l).rk_dual
    (by rw [mul_assoc (1 + _), e.idem.eq]; exact e.blown_idem ..)
    (by rw [← mul_assoc f, e.blows, e.idem.eq, e.idem.eq])

lemma covers (e : D.Exterior f) (l) :
    (D.fullX + f) * ((1 + D.breeze r i l) * f) = (1 + D.breeze r i l) * f := by
  rw [← mul_assoc, add_mul, e.blows, mul_add, D.full_breeze, mul_one,
    add_mul, add_mul, e.idem.eq, e.left, zero_add, add_mul, one_mul, add_comm]

lemma add (e : D.Exterior f) (e' : D.Exterior g) (h : OrthIdem f g) :
    D.Exterior (f + g) where
  idem := h.add
  left := by rw [mul_add, e.left, e'.left, add_zero]
  right := by rw [add_mul, e.right, e'.right, add_zero]
  mem _ _ := D.plain.add_mem (e.mem ..) (e'.mem ..)

lemma blown_orth (e : D.Exterior f) (e' : D.Exterior g) (h : OrthIdem f g) (l) :
    OrthIdem ((1 + D.breeze r i l) * f) ((1 + D.breeze r i l) * g) where
  left := e.blown_idem ..
  right := e'.blown_idem ..
  mul := by rw [mul_assoc, ← mul_assoc f, e.blows, h.mul, mul_zero]
  rev := by rw [mul_assoc, ← mul_assoc g, e'.blows, h.rev, mul_zero]

lemma zero (D : Board A B t J ρ) : D.Exterior 0 :=
  ⟨.zero, mul_zero _, zero_mul _, fun _ _ => D.plain.zero_mem⟩

end Exterior

lemma exterior_pad : D.Exterior D.pad where
  idem := D.pad_idem
  left := (B.apart_xu J).paste_mul ..
  right := (B.apart_ux J).paste_mul ..
  mem := paste_mem _ _ _ (by intro i j; rw [Matrix.one_apply]; split <;> simp)

namespace Sound
variable {D} (s : D.Sound)
include s

lemma orth_pad : OrthIdem D.pad D.yTail :=
  ⟨D.pad_idem, s.yTail_idem, (B.apart_uy J).paste_mul .., (B.apart_yu J).paste_mul ..⟩

lemma orth_head : OrthIdem D.topOp D.yHead where
  left := s.topOp_idem
  right := s.yHead_idem
  mul := by
    rw [topOp, add_mul, yHead, yTail, pad_paste, (B.apart_uy J).paste_mul,
      paste_mul, sub_mul, one_mul, s.y_idem.eq, sub_self, paste_zero, zero_add]
  rev := by
    rw [topOp, mul_add, yHead, yTail, pad_paste, (B.apart_yu J).paste_mul,
      paste_mul, mul_sub, mul_one, s.y_idem.eq, sub_self, paste_zero, zero_add]

lemma exterior_yHead : D.Exterior D.yHead where
  idem := s.yHead_idem
  left := (B.apart_xy J).paste_mul ..
  right := (B.apart_yx J).paste_mul ..
  mem := paste_mem _ _ _ s.y_mem

lemma exterior_yTail : D.Exterior D.yTail where
  idem := s.yTail_idem
  left := (B.apart_xy J).paste_mul ..
  right := (B.apart_yx J).paste_mul ..
  mem := paste_mem _ _ _ (by
    intro i j
    rw [Matrix.sub_apply, Matrix.one_apply]
    exact D.plain.sub_mem (by split <;> simp) (s.y_mem ..))

lemma exterior_top : D.Exterior D.topOp :=
  D.exterior_pad.add s.exterior_yTail s.orth_pad

private lemma diag_mem {K : Type} [DecidableEq K] (d) (a b : K) :
    diagConst (D.back d) a b ∈ D.plain := by
  rw [diagConst, Matrix.diagonal_apply]
  split
  · exact D.plain.mul_mem (s.pick_mem _) (s.eval_mem _)
  · exact D.plain.zero_mem

lemma exterior_span (d) : D.Exterior (D.spanOp d) where
  idem := s.spanOp_idem _
  left := (B.apart_xu J).paste_mul ..
  right := (B.apart_ux J).paste_mul ..
  mem := paste_mem _ _ _ (by
    rw [liftU_eq]
    intro i j
    rw [Matrix.add_apply]
    exact D.plain.add_mem (paste_mem _ _ _ (s.diag_mem _) ..)
      (paste_mem _ _ _ (s.diag_mem _) ..))

omit s in
lemma span_on (d) : D.topOp * D.spanOp d = D.spanOp d := by
  rw [topOp, add_mul, yTail, spanOp, pad_paste, paste_mul, one_mul,
    (B.apart_yu J).paste_mul, add_zero]

lemma exterior_wing (Q) : D.Exterior (D.wingOp Q) where
  idem := D.wing_idem Q
  left := by rw [wingOp, mul_add, D.exterior_pad.left, fullX, (B.apart_xy J).paste_mul, zero_add]
  right := by rw [wingOp, add_mul, D.exterior_pad.right, fullX, (B.apart_ux J).paste_mul, zero_add]
  mem i j := by
    rw [wingOp, Matrix.add_apply]
    exact D.plain.add_mem (D.exterior_pad.mem ..)
      (paste_mem _ _ _ (fun _ _ => s.eval_mem _) ..)

lemma wing_sub (Q) : SubIdem (D.wingOp Q) (D.topOp + D.yHead) := by
  refine ⟨D.wing_idem Q, s.orth_head.add, ?_, ?_⟩ <;>
    simp [topOp, yTail, yHead, add_assoc, ← paste_add, wingOp, D.pad_paste, mul_add,
      add_mul, Apart.paste_mul]

lemma wing_rank (l Q) : (D.read l).rk (D.wingOp Q) = B.s + 1 := by
  rw [← s.rank_pad l]
  exact (D.read l).rk_dual
    (by rw [D.wing_pad, (D.wing_idem Q).eq]) (by rw [D.pad_wing, D.pad_idem.eq])

lemma wing_overlap (l Q) :
    (B.s : ℝ) + 1 - B.s * t.yBits.val ≤ pairing
      ((D.read l).pos D.topOp) ((D.read l).pos (D.wingOp Q)) := by
  have h := (D.read l).cross_overlap s.orth_head.subLeft (s.wing_sub Q)
  rw [(D.read l).rk_orth s.orth_head, s.rank_yHead, s.wing_rank] at h
  linarith only [h]

lemma back_rank {K : Type} [Fintype K] [DecidableEq K]
    (l d) (i : K ↪ B.Ax J) :
    (D.read l).rk (paste i i (diagConst (D.back d))) = Fintype.card K * d.val := by
  rw [← (s.pref_diag l d i).1, pref, back]
  have h := (D.read l).rk_shift (x := paste i i (diagConst (D.jack d)))
    (y := paste i i (diagConst (D.pick d)))
    (by rw [paste_mul, paste_mul, diag_mul, diag_mul, s.jack_pick])
  simpa only [paste_mul, diag_mul] using h.symm

lemma span_rank (l d) :
    (D.read l).rk (D.spanOp d) = Static.value B (.lift d) := by
  rw [spanOp, liftU_eq, paste_add,
    (D.read l).rk_add (paste_idem _ (paste_idem _ (diag_idem (s.back_idem _))))
      (paste_idem _ (paste_idem _ (diag_idem (s.back_idem _))))
      (by rw [paste_mul, B.apart_sn.paste_mul, paste_zero])
      (by rw [paste_mul, B.apart_ns.paste_mul, paste_zero]),
    paste_paste, paste_paste, s.back_rank, s.back_rank]
  simp [Blocks.Y, Static.value]

lemma xTail_sub : SubIdem D.xTail D.fullX :=
  ⟨s.xTail_idem, D.full_idem,
    by rw [xTail, fullX, paste_mul, mul_one],
    by rw [xTail, fullX, paste_mul, one_mul]⟩

omit s in
lemma full_sub_tail : D.fullX - D.xTail = D.xCut := by
  rw [fullX, xTail, ← paste_sub, diag_one_sub, sub_sub_cancel, xCut]

lemma nX_self (l) : pairing (D.nX l) (D.nX l) = B.r * B.s * (1 - t.xBits.val) := by
  have h := (D.read l).rk_sub s.xTail_sub
  rw [full_sub_tail, xCut, (s.pref_diag _ _ _).1, fullX, s.rank_full] at h
  simp only [Blocks.X, Blocks.Y, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
  rw [show D.nX l = (D.read l).neg D.xTail from rfl,
    (D.read l).neg_self s.xTail_idem.vreg]
  linarith only [h]

lemma pos_full_nX (l) :
    coneAdd ((D.read l).pos D.fullX) (D.nX l) = (D.read l).pos D.xCut := by
  rw [← full_sub_tail]
  exact (D.read l).pos_sub s.xTail_sub

lemma nX_pair (l) : 0 ≤ pairing (D.nX l) ((D.read l).pos D.topOp) := by
  rw [pairing_comm]
  have h := s.exterior_top.orth.of_sub s.xTail_sub
  exact (D.read l).disj_pair h.right.vreg h.left.vreg h.mul

lemma suffix_static (l l') :
    (D.read l).pos D.topOp = (D.read l').pos D.topOp :=
  (s.static l l' _ s.topOp_idem.vreg s.exterior_top.mem).1

lemma suffix_self (l) :
    pairing ((D.read l).pos D.topOp) ((D.read l).pos D.topOp) =
      Static.value (t := t) B .suffix := by
  rw [(D.read l).pos_self s.topOp_idem.vreg, s.rank_topOp]

lemma static_charge (l) (a : Static t) :
    a.value B ≤ pairing ((D.read l).pos D.topOp) (D.staticRay l a) := by
  cases a with
  | suffix => exact (s.suffix_self l).symm.le
  | negPad =>
    rw [Static.value, ← s.rank_pad l]
    exact (D.read l).sub_charge s.orth_pad.subLeft
  | negY =>
    exact (D.read l).disj_pair s.topOp_idem.vreg s.yHead_idem.vreg s.orth_head.rev
  | lift d =>
    rw [← s.span_rank l]
    exact (D.read l).pos_le_pair s.topOp_idem.vreg (s.spanOp_idem d).vreg (s.spanOp_idem d).vreg
      ⟨_, span_on d⟩ ⟨_, s.spanOp_idem d⟩

end Sound
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Board
