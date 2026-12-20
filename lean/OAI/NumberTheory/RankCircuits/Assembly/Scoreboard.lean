/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Purse
public import OAI.NumberTheory.RankCircuits.Collision.Desk

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open ScaleSeq St SQ Eng

section
omit [PlaceAPI]
variable {H : Scale}

/-- Pass upper bounds from raw to residue. -/
def Covers (x : ℝˢ) (y : H.R) := y.val ≤ₐ[2] x

lemma Covers.capped {x} {y : H.R} (h : Covers x y) {a} (k : Capped x a) :
    Capped y a := by
  have t : y.val ≤ₐ[2] std a := AlmostLE.trans h k
  change y ≤ₐ[2] H.ofReal a
  rtrop only [t]

lemma Covers.add {x x'} {y y' : H.R} (h : Covers x y) (k : Covers x' y') :
    Covers (x + x') (y + y') := AlmostLE.add h k

lemma Covers.sum {I : Type} [Fintype I] {f : I → ℝˢ} {g : I → H.R}
    (h : ∀ i, Covers (f i) (g i)) :
    Covers (∑ i, f i) (∑ i, g i) := by
  classical
  generalize (Finset.univ : Finset I) = t
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact AlmostLE.refl _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a).add ih

lemma Covers.scale {x} {y : H.R} (h : Covers x y) {a : ℝ} (p : 0 ≤ a) :
    Covers (std a * x) (H.ofReal a * y) :=
  AlmostLE.mul_left_nonneg (z:=std a) h (show 0 ≤ std a by standardize; exact p) (by trop only)

end


namespace Layout

variable {I E : Type} (L : Layout I E) {ε : ℝˢ}
local notation "ι" => z.main.G.ofReal
local notation "Q" j:max => L.board z j ε

variable (p : Pace ε)
include p

lemma covers_tally (G : Gear z.rankR) {s} (X A B : (z.main.X s).Flag) :
    Covers ((price z.torque (std G.m) s X A - price z.torque (std G.m) s X B) / ε^2)
      (tally G ε X X A B) := by
  rw [← tally_res p G, ← rating_eq G, ← rating_eq G]
  unfold Covers
  trop only [p]

lemma single_covers (G : Gear z.rankR) (i)
    (X A B : (z.main.X ((Q none).s i)).Flag) :
    Covers ((Q none).score z.torque ε (std G.m) i X A B)
      (ι (L.slot i).buy * tally G ε X X A B) := by
  have t : (Q none).α i * ((Q none).s i).mu = std (L.slot i).buy := by
    rw [board_s,board_α,Strip.slot_mu _ p.1,Recipe.alpha_none,
      ← Strip.vol_α,std_mul]
    field_simp [p.1.ne']
  rw [Board.score,t,mul_div_assoc]
  exact (covers_tally p G X A B).scale (L.slot i).buy_pos.le

lemma play_covers [Fintype I] (G : Gear z.rankR) (j : L.d.Run)
    (X A B : (Q j).Flags) :
    Covers (∑ i, (Q j).score z.torque ε (std G.m) i (X i) (A i) (B i))
      (ι (L.d.tag j) * ∑ i, ι (L.slot i).buy * tally G ε (X i) (X i) (A i) (B i)) := by
  rw [Finset.mul_sum]
  refine Covers.sum fun i => ?_
  have t : (Q j).α i * ((Q j).s i).mu = std (L.d.tag j) * std (L.slot i).buy := by
    rw [board_s,board_α,Strip.slot_mu _ p.1,Recipe.alpha_some,
      ← Strip.vol_α,std_mul,std_mul]
    field_simp [p.1.ne']
  rw [Board.score,t,mul_div_assoc,mul_assoc]
  exact ((covers_tally p G (X i) (A i) (B i)).scale (L.slot i).buy_pos.le).scale
    (zero_le_one.trans (L.d.tag_range j).1)
