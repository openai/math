module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Mark
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps

/-!
# Reduction defects debited to the board toll
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

theorem rebate_reduce (X : Shape c.sky) (d e : Spot c b i) :
    L.tab X.side i d + L.tab X.side i e + ↑(X.mass * (L.reduce X).gain d e : ℝ) ≤
      L.tab X.side i (d ⊔ e) + L.tab X.side i (d ⊓ e) := by
  let x := L.spatter X d ⊓ L.spatter X e
  have hi : x ≤ L.spatter X (d ⊔ e) := inf_le_of_left_le (L.spatter_mono _ le_sup_left)
  have lo : L.spatter X (d ⊓ e) ≤ x :=
    le_inf (L.spatter_mono _ inf_le_left) (L.spatter_mono _ inf_le_right)
  have h := (L.mark X.side x).supermod d e
  simp only [mark_eq] at h
  rw [inf_of_le_left (show x ≤ _ from inf_le_left), inf_of_le_left (show x ≤ _ from inf_le_right),
    inf_of_le_left hi, inf_of_le_right lo, add_add_add_comm, add_add_add_comm (L.tab _ _ (d ⊔ e)),
    ← EReal.coe_add, ← EReal.coe_add] at h
  have g : X.mass * (L.reduce X).gain d e = (X.mass*rk x + X.mass*rk x) -
      (X.mass*rk x + X.mass*rk (L.spatter X (d ⊓ e))) := by
    change X.mass * (rk x - rk (L.spatter X (d ⊓ e))) = _
    ring
  rw [g, EReal.coe_sub, ← add_sub_assoc]
  exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mpr h

theorem charge_reduce (X : Shape c.sky) (d e : Spot c b i) :
    (L.toll X.side).bill (d ⊔ e) + (L.toll X.side).bill (d ⊓ e) +
      ↑(X.mass * (L.reduce X).gain d e : ℝ) ≤
      (L.toll X.side).bill d + (L.toll X.side).bill e := by
  let D := L.tab X.side i
  have h (x y : Spot c b i) :
      -(D x + D y) = (L.toll X.side).bill x + (L.toll X.side).bill y := by
    rw [EReal.neg_add (.inr (D.ne_top y)) (.inl (D.ne_top x))]
    rfl
  rw [← h, ← h]
  apply (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mp
  rw [← EReal.neg_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))]
  exact EReal.neg_le_neg_iff.mpr (L.rebate_reduce X d e)

variable {ι : Type} [Fintype ι] {Z : ι → Shape c.sky}

theorem gain_sum (m : X.Partition Z) (d e : Spot c b i) :
    X.mass * (L.reduce X).gain d e = ∑ j, (Z j).mass * (L.reduce (Z j)).gain d e := by
  have split := L.law.split m
  unfold Beam.gain
  rw [split.rk_eq, split.rk_eq ((L.reduce X).cut (d ⊓ e)),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have p (x : Spot c b i) :
      (L.base.proj m j).cut ((L.reduce X).cut x) = (L.reduce (Z j)).cut x :=
    L.crop_spatter _ _
  rw [← mul_sub, ← mul_assoc, m.mass_mul_weight, (split.exact j).inf, p, p, p]

theorem charges (hs : ∀ j, (Z j).side = s)
    (ha : Pairwise fun i j => (Z i).Apart (Z j)) :
    (L.toll s).Charges (fun i => L.reduce (Z i)) (fun i => (Z i).mass) := by
  intro i d e
  rw [← L.gain_sum (s.partition_join hs ha)]
  exact L.charge_reduce (s.join Z) d e

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
