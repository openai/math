module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Rake.ShearInput
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ShearJet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Global
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Check
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.TracerAxis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree

/-!
# Two-variable shear via translated reach
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open OC ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open scoped Ac

variable {s : Scale} {B : Base} (r : Realization s B)
  {G : Type} [Finite G] (S : SectorRay B G)

namespace Rake

private lemma start_twist (w : ℝ) (hw : 0 ≤ w) (tr : (axes r w).TwistLaw S 0) :
    (shelf r w).Integral ((axes r w).twist S 0) (aid _) := by
  have h := lower_slice r tr.gauge le_rfl hw le_rfl
  have fee (z : ℝ) : S.fee 0 z = 0 := by ext; simp [SectorRay.fee]
  rwa [slice_full, fee, fee, inf_idem, neg_zero, map_zero, Bundle.budget_zero] at h

private lemma signs {e : ℤ} (he : |e| ≤ 1) (m : ℕ) :
    ∃ p ≤ m, ∃ q ≤ m,
      (p:ℝ)-q = (m:ℝ)*e ∧
      ∀ a : Toric.DyadRoot, (a^e)^m = a^p / a^q := by
  obtain ⟨l,u⟩ := abs_le.mp he
  interval_cases e
  · exact ⟨0, by simp, m, le_rfl, by simp, by simp⟩
  · exact ⟨0, by simp, 0, by simp, by simp, by simp⟩
  · exact ⟨m, le_rfl, 0, by simp, by simp, by simp⟩


private def offset (x : ℝ) : B.R.Twist := manyTwist S.v (fun g => x * S.δ g)

private lemma shifted (ok : S.Good) {A : B.R.Bundle} (n : A.Neutral) (x : ℝ) :
    (A.twist (offset S x)).Neutral := by
  let := Fintype.ofFinite G
  have h : (offset S x).deg = 0 := by
    simp only [offset, deg_manyTwist, ok.weight, ← Finset.mul_sum, ok.balance, mul_zero]
  constructor
  · simp [h,n.deg]
  · intro y
    simpa [Bundle.d_twist,h] using n.nonpos y

private lemma invest {A U V : B.R.Bundle} {f : Mor A.gen (U.tensor V).gen} {d : B.R.Twist}
    (h : A.Budget (U.tensor V) f d) :
    A.Integral (U.tensor (V.twist d)) f := by
  have k := h.seq ((U.integral_aid.budget).tensor (V.to_twist d))
  rw [tMap_aid, zero_add, add_neg_cancel, Bundle.budget_zero] at k
  erw [Mor.seq_aid] at k
  exact k


variable [RawAPI]

private lemma pay (tr : ∀ {w : ℝ}, 0 < w → ∀ c, (axes r w).TwistLaw S c)
    {A w D : ℝ} (ha : 0 < A) (hw : 0 < w) (hd : 0 < D)
    (p q : ℕ) (b c : ℝ) :
    (((axes r A).twist S b).tensor ((axes r w).twist S c)).Budget
      (((axes r w).twist S ((p-q)*b+c)).tensor ((axes r D).twist S b))
      (shear r A w D p q) (offset S (b*q*w)) := by
  have u := (rayTraced r ha.le (tr ha b).gauge).tensor (rayTraced r hw.le (tr hw c).gauge)
  have v := (rayTraced r hw.le (tr hw ((p-q)*b+c)).gauge).tensor
    (rayTraced r hd.le (tr hd b).gauge)
  have fee : Paid (F := (⊥ : LField)) (shearM s A w D p q) 0 := paid_shearM
  rw [offset, ← zero_add (manyTwist ..)]
  refine u.budget v fee.adm (fee.integral r _ _).budget ?_
  intro g
  have h := reach_shearM (F := (⊥ : LField)) (s := s) (A := A) (D := D) (p := p) (q := q)
    hw.le (b*S.δ g) (c*S.δ g)
  rw [← mul_assoc, ← add_mul] at h
  rw [show b*q*w*S.δ g = b*S.δ g*q*w by ring]
  exact h

theorem of_jet [B.Valid]
    (L : ∀ {w : ℝ}, 0 < w → (axes r w).Law) (ok : S.Good)
    (tr : ∀ {w : ℝ}, 0 < w → ∀ c, (axes r w).TwistLaw S c)
    (j : ShearJet r) :
    Rake (axes r) S := by
  refine ⟨L,fun h b => (tr h b).neutral,
    fun h => start_twist r S _ h.le (tr h 0),?_⟩
  intro w A m hw hm h e he b c
  obtain ⟨p,hp,q,hq,eq,root⟩ := signs he m
  let D := A - m*w
  have ha := (mul_pos (Nat.cast_pos.mpr hm) hw).trans h
  have hd : 0 < D := sub_pos.mpr h
  have sum : A = D + m*w := (sub_add_cancel ..).symm
  let W := ((axes r D).twist S b).twist (offset S (b*q*w))
  have nr : W.rank = D := (L hd).rank
  refine ⟨⟨W, shifted S ok (tr hd b).neutral _, hd.trans_eq nr.symm⟩, nr,
    shear r A w D p q, ?_, ?_, ?_⟩
  · have h := invest (pay r S tr ha hw hd p q b c)
    rw [eq, mul_assoc (m:ℝ)] at h
    exact h
  · exact Mor.epic_iff_range.mpr (RawAPI.onto r (pair s A w) (pair s w D)
      paid_shearM.adm (rank_shearM hw.le hd.le sum hp hq))
  · intro a t h d hp' dp
    rw [root]
    exact j A w D m p q hm hw hd sum hp hq a t h d hp' dp

end Rake
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
