module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wall
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PrismLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen

/-!
# One wall: projecting scores onto blocks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

namespace Paint
variable {R : Arith} [Full R] (v : R.Place) [v.canSpec.Good]
    {A X : Reg R}
variable (w : Wall v A.b)

def slot (G : BS X) : Sb (deck v X.b.obj) :=
  (v.proj (-1) 1 X.b.obj).push ((liftAt v _ G.s).part 1)

lemma grow {G : BS X} (h : G.s.InRange (-1) 1) :
    v.grow (-1) 1 X.b (slot v G) = liftAt v _ G.s := by
  have k := LiftAt.bounds v h
  rw [slot, v.grow_push_part _ _ _ _ k.2, min_eq_left (by norm_num : (-1:ℝ) ≤ 1),
    sup_eq_left.mpr k.1]

lemma slot_mono {G H : BS X} (hg : G.s.InRange (-1) 1) (hh : H.s.InRange (-1) 1)
    (h : G.s ≤ H.s) : slot v G ≤ slot v H := by
  rw [← v.grow_le_grow, grow v hg, grow v hh]
  exact LiftAt.mono v G.bd H.bd h

variable {v} (U : w.Block → BS X)

def castSlot (r : w.Block) : Sb (deck v ((w.along X.b).dst r).obj) :=
  v.rgt (-1) 1 (w.dst r) X.b (slot v (U r))

def paint : v.Lat (A.b.tensor X.b) :=
  v.grow (-1) 1 _ ((w.along X.b).ask (castSlot w U))

theorem upper : paint w U ≤ v.scalarLat _ 1 := v.grow_upper _ _ _ _

variable (cap : ∀ r, (U r).s.InRange (-1) 1)
include cap

lemma pass {F : BS X} (hf : F.s.InRange (-1) 1) (h : w.Block → Prop)
    (over : ∀ r, h r → F.s ≤ (U r).s)
    {D : R.Bundle} (f : Mor D.obj A.b.obj)
    (kill : ∀ r, ¬h r → (deck v).map f ≫ₐ w.row r = 0) :
    ((0 : v.Lat D).tensor (liftAt v X.b F.s)).form.Integral
      (paint w U).form (D.map A.b f ⊗ₐ aid _) := by
  rw [← grow v hf, v.zero_tensor_grow, paint,
    ← X.b.map_aid, ← Bundle.map_tensor, Place.integral_grow_iff]
  refine Finset.le_inf fun r _ => Mor.push_le_iff.mp ?_
  rw [← Mor.seq_push, ← Deck.right_map]
  rw [show (w.along X.b).row r = Deck.right v (w.row r) (aid _) from rfl,
      ← Deck.right_seq, Mor.aid_seq]
  by_cases hr : h r
  · exact (Deck.right_cylinder v D (w.dst r) X.b _ _).trans
      (v.rgt_mono _ _ _ _ (slot_mono v hf (cap r) (over _ hr)))
  · rw [kill _ hr, Deck.right_zero, Mor.zero_push]
    exact bot_le

omit cap [Full R] [v.canSpec.Good] in
private lemma size (A B : R.Bundle) :
    v.len (deck v (A.tensor B).obj) = 2 * (A.rank * B.rank) := by
  rw [deck, Place.len_reduce, show width (-1) 1 = 2 by norm_num [width],
    ← Bundle.rank_eq_rk, show (A.tensor B).rank = A.rank * B.rank from R.rank_tensor ..]

private lemma loss {η : ℝ} (m : ∀ r, (U r).mean ≤ η) (r : w.Block) :
    (w.dst r).rank * ((1-η) * X.b.rank) ≤
      v.len (deck v ((w.dst r).tensor X.b).obj) - v.len (castSlot w U r).obj := by
  have k := m r
  rw [BS.mean, Score.nmean, show Ranked.rk (⊤ : X.Cut) = X.b.rank from Sb.rk_top _,
    div_le_iff₀ X.pos, ← LiftAt.rank v (U r).bd, ← grow v (cap r),
    Place.rank_grow, min_eq_left (by norm_num)] at k
  rw [size, castSlot, Place.len_rgt]
  have nn : 0 ≤ (w.dst r).rank := R.rank_nonneg _
  linear_combination (w.dst r).rank * k

lemma rank {δ η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) (hδ : 0 ≤ δ)
    (mass : (1-δ)*A.b.rank ≤ w.mass) (m : ∀ r, (U r).mean ≤ η) :
    Ranked.rk (paint w U) ≤ (η+δ) * (A.b.rank * X.b.rank) := by
  have h := (mul_le_mul_of_nonneg_right mass
    (mul_nonneg (sub_nonneg.mpr hη') X.pos.le))
  rw [Wall.mass, Finset.sum_mul] at h
  have k : (1-δ)*A.b.rank * ((1-η) * X.b.rank) ≤
      ∑ r, (v.len (deck v ((w.along X.b).dst r).obj) - v.len (castSlot w U r).obj) :=
    h.trans (Finset.sum_le_sum fun r _ => loss w U cap m r)
  rw [paint, Place.rank_grow, min_eq_left (by norm_num), Wall.len_ask, size,
    show (A.b.tensor X.b).rank = A.b.rank * X.b.rank from R.rank_tensor ..]
  apply (add_le_add le_rfl (sub_le_sub le_rfl k)).trans
  linear_combination mul_nonneg (mul_nonneg (mul_nonneg hδ hη) A.pos.le) X.pos.le

end Paint
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
