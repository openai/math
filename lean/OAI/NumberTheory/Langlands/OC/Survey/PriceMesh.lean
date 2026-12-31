module

public import OAI.NumberTheory.Langlands.OC.Price
public import OAI.NumberTheory.Langlands.OC.RodsBounds
import OAI.NumberTheory.Langlands.OC.TameBasic

/-!
Diagonal lengths by dyadic subdivision.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections

namespace Survey
open Rods

variable {s : Scale} {B : Base} {F : LField} {v : Place F}
variable [WinAPI]
variable (p : Survey s B v) (X : Wire s)

private theorem split (d : Rods X.space v.Comp) (h : (diag d).AtMost 0)
    (S : ∀ i, Set (X.space.basis i)) :
    let L := Wire.leaf (part S)
    let R := Wire.leaf (part Sᶜ)
    p.price X X (diag d) =
      p.price L L (diag (sub S d)) + p.price R R (diag (sub Sᶜ d)) := by
  intro L R
  have u (T : ∀ i, Set (X.space.basis i)) : (emb (R := v.Comp) T).AtMost 0 :=
    Mat.atMost_ofFn _
  have k (i) : Disjoint (S i) (Sᶜ i) := disjoint_compl_right
  rw [diag_split S d]
  exact p.price_sum X L R
    ⟨rfl,(u S).transpose⟩ ⟨rfl,(u Sᶜ).transpose⟩
    ⟨rfl,u S⟩ ⟨rfl,u Sᶜ⟩
    (emb_id _) (emb_id _)
    (emb_disjoint _ _ k) (emb_disjoint _ _ fun i => (k i).symm)
    ⟨rfl,atMost_sub S d h⟩ ⟨rfl,atMost_sub Sᶜ d h⟩

variable [AdeleBoxBound] [WireAPI] [PathAPI]

private theorem mesh (n : ℕ)
    (d : Rods X.space v.Comp)
    (a b : ℝ) (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ p.width)
    (lo : Low d p.width a) (hi : (diag d).AtMost (b - p.width)) :
    |raw d p.width - p.price X X (diag d)| ≤ ((b-a) / 2^n) * X.space.rank := by
  induction n generalizing X a b with
  | zero =>
    obtain ⟨_,l,u⟩ := size_bounds (ha.trans ab) lo hi
    have c : Cheap (diag d) := ⟨rfl,hi.mono (sub_nonpos.mpr hb)⟩
    have lp : a * X.space.rank ≤ p.price X X (diag d) := by
      rcases ha.eq_or_lt with h|h
      · rw [← h, zero_mul]
        exact p.price_nonneg ..
      have g := lo.inv h
      have r := p.price_lower X (sub_nonneg.mpr (ab.trans hb))
        (sub_le_self _ ha) c g.1 g.2
      rwa [sub_sub_cancel] at r
    have up := p.price_upper X (sub_nonneg.mpr hb) (sub_le_self _ (ha.trans ab))
      (M := diag d) (by rwa [neg_sub])
    rw [sub_sub_cancel] at up
    rw [pow_zero, div_one, sub_mul]
    exact abs_sub_le_iff.mpr ⟨sub_le_sub u lp, sub_le_sub up l⟩
  | succ n ih =>
    let m := (a+b)/2
    have am : a ≤ m := by dsimp [m]; linarith
    have mb : m ≤ b := by dsimp [m]; linarith
    let S := fun i => {x | reach p.width (s.K i) ‖d i x‖ ≤ m}
    let L := Wire.leaf (part S)
    let R := Wire.leaf (part Sᶜ)
    have l := ih L (sub S d) a m ha am (mb.trans hb) (lo.sub S)
      (cost_of_reach (ha.trans am) (fun _ x => x.property))
    have r := ih R (sub Sᶜ d) m b (ha.trans am) mb hb
      (fun _ x => le_of_not_ge x.property) (atMost_sub Sᶜ d hi)
    have left : (m-a)/2^n = (b-a : ℝ)/2^(n+1) := by dsimp [m]; ring
    rw [left] at l
    rw [show b-m = m-a by dsimp [m]; ring, left] at r
    rw [raw_split (ha.trans ab) hi S, split p X d (hi.mono (sub_nonpos.mpr hb)) S,
      add_sub_add_comm, rank_split S, mul_add]
    exact (abs_add_le ..).trans (add_le_add l r)

/-- Evaluated diagonal image length. -/
theorem tendsto_price_diag (d : Rods X.space v.Comp) (h : (diag d).AtMost 0) :
    Tendsto (size d p.width) s.U (𝓝 (p.price X X (diag d))) := by
  have lo := Low.zero d p.width
  have hi : (diag d).AtMost (p.width - p.width) := by rwa [sub_self]
  have lim : Tendsto (fun n : ℕ => ((p.width-0)/2^n) * X.space.rank) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_const_nhds.div_atTop (a := p.width - 0)
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).mul_const X.space.rank
  have eq := abs_nonpos_iff.mp (ge_of_tendsto lim
    (.of_forall fun n => mesh p X n d 0 p.width le_rfl p.width_nonneg le_rfl lo hi))
  rw [← sub_eq_zero.mp eq]
  exact (size_bounds p.width_nonneg lo hi).1

end Survey
end OAI.NumberTheory.Langlands.OC
