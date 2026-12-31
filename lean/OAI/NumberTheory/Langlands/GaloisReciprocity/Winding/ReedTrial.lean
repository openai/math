module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Reed
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Face
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.CouponTrial
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Reeds supply coupon trials

Dial increases at one label. The old sum strip is a barrier.
By transmission and recovery, the aggregate test has tiny gap to
this barrier. It displays precisely the coupons needed for the
trial, with income the cross-payout minus front error.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections
variable {X : Type*} [Lattice X] [Ranked X] [BT X]
         {Y : Type*} [Lattice Y] [Ranked Y] [BT Y]
         {Z : Type} [Lattice Z] [Ranked Z] [BT Z]

variable {R : Arith} [R.Coherent] {K : GField} {b : ℝ}
    (A V : R.Bundle)
    (P : BT.Product X Y Z)
    {o : X} {p : Y}
    (Qx : Prism A.Cut o) (Qy : Prism V.Cut p)
    (Q : Prism (A.tensor V).Cut (P.mul o p))

variable {k a : K.G → ℝ} {f g : K.G → ℝ → ℝ} {i : K.G}
    {J : FBand b} {c L w : ℝ}

/-- Fund rates for dial `f`. -/
def rates (J : FBand b) (f : K.G → ℝ → ℝ) (j : K.G) (x : ℝ) := J.lower * f j x

lemma Eligible.rates_funds (hf : Eligible J w L a f) (ha : ∀ j, a j ≤ c) :
    Funds L (J.lower * c) (rates J f) where
  speed j x y := by
    rw [rates,rates,← mul_sub]
    rcases le_total x y with h|h
    · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos J.lower_pos.le (sub_nonpos.mpr (hf.mono j h))
    rw [max_eq_left (sub_nonneg.mpr h)]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr J.lt.le)
        (sub_nonneg.mpr (hf.mono j h))).trans (hf.lip j h)
  nonneg j x := mul_nonneg J.lower_pos.le (hf.nonneg j x)
  le j x := mul_le_mul_of_nonneg_left ((hf.le j x).trans (ha j)) J.lower_pos.le

lemma payout_le_receipt {δ d : ℝ} (hd : 0 ≤ d) (h : ∀ x, g i x - f i x ≤ δ) (x) :
    payout J k f i (d*δ) x ≤
      receipt (rates J f) (orbitTip k i d) x - d * rates J g i x := by
  classical
  have hsum : receipt (rates J f) (orbitTip k i d) x =
      J.lower * graphRow k i (fun j => f j x) + d * rates J f i x := by
    unfold receipt orbitTip
    simp only [add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,graphRow]
    rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by unfold rates; ring
  rw [payout,hsum,rates,rates]
  linarith only [mul_le_mul_of_nonneg_left (h x) (mul_nonneg J.lower_pos.le hd)]

variable {A V P Qx Qy Q}
    [MetricSpace Y] [BTMetric Y] [CompleteSpace Y]
    [MetricSpace Z] [BTMetric Z] [CompleteSpace Z]
    {slot : Profile K.G → A.Cut} {M : K.G → Score2 V.Cut}
    {r : K.G → ℝ → X}

section

variable (h : Blends A V P Qx Qy Q) (hr : Fronts A Qx slot J c r)
    (ha : ∀ j, a j ≤ c)

include h hr ha

private lemma barrier (hf : Eligible J w L a f)
    (hL : 0 < L) {H D : ℝ} (hH : 0 < H) (hD : D * (J.lower * c) ≤ H) :
    Screens P o p r (tones V Qy M) L (rates J f) D
      (Q.strip 0 H (⨆ j, pieces A V slot J f M j)) := by
  refine ⟨by simpa using Q.le_strip 0 H _,?_⟩
  intro j t ht ht'
  obtain ⟨F,hF,hF0,hslot⟩ := hr j t ht
  have hund := hf.rates_funds ha
  have hp := mul_pos hL ht
  rw [← hF, pulse, tones, ← Qy.send_apt, ← h]
  have hs := hund.speed_one j ht.le
  refine (send_under A V F (M j) (response _ _) Q hp (f j)
    (fun x => t * rates J f j x) 0 hH hF0
    (fun x => (hslot _ (hf.nonneg _ _) ((hf.le _ _).trans (ha j))).le)
    ?_ ?_ (le_iSup (pieces A V slot J f M) j)).trans_eq (shift_zero _)
  · intro x
    rw [hs.response_mul hp,add_zero]
  · intro x
    rw [hs.response_mul hp,add_zero]
    exact (mul_le_mul ht' (hund.le j x) (hund.nonneg ..) (ht.le.trans ht')).trans hD

private lemma display (hg : Eligible J w L a g)
    (hslot_zero : slot (stamp J i 0) = ⊥)
    {t d : ℝ} (ht : 0 < t) (hd : 0 < d)
    (u v : ℝ → ℝ) (hs : Speed t u) (hpaid : ∀ x, v x ≤ u x - d * rates J g i x)
    (s) :
    Q.strip 0 s (piece A V slot J i (coupon v (g i) s) (M i)) ≤
      P.mul (r i d) (pulse p (tones V Qy M i t) t u) ⊔ P.mul o p := by
  obtain ⟨F,hF,_,hslot⟩ := hr i d hd
  rw [← hF,pulse,tones, ← Qy.send_apt, ← h]
  refine send_display _ _ _ _ _ _ ht v (g i) (fun x => d * rates J g i x)
    hslot_zero (fun x => (hslot _ (hg.nonneg _ _) ((hg.le _ _).trans (ha i))).ge) ?_ _
  intro x
  rw [hs.response_mul ht]
  exact hpaid x

end

private lemma reed_trial (h : Blends A V P Qx Qy Q) (hk : GraphKernel k)
    (ha : ∀ j, a j ≤ c) (hL : 0 < L)
    (hf : Eligible J w L a f) (hg : Eligible J w L a g)
    (hslot_zero : slot (stamp J i 0) = ⊥)
    {d η : ℝ} (hd : 0 < d) (hd' : (∑ j, k j) ≤ d)
    (hs : Reed A V P Qx Qy slot M k L J c i d η)
    {δ : ℝ} (hδ : ∀ x, g i x - f i x ≤ δ)
    {ε : ℝ} (hε : η * BT.mass Y < ε) :
    let v := payout J k f i (d * δ)
    ∃ H : ℝ, 0 < H ∧ (∀ t, v t ≤ H) ∧
      ∃ z, gap z (Q.strip 0 H (⨆ j, pieces A V slot J f M j)) ≤ ε ∧
        ∀ t, 0 < t → t ≤ H →
          Q.strip 0 t (piece A V slot J i (coupon v (g i) t) (M i)) ≤ z := by
  have hc := mul_nonneg J.lower_pos.le ((hf.bound_nonneg i).trans (ha i))
  let tip := orbitTip k i d
  have htip : 0 ≤ tip := orbitTip_nonneg hk.nonneg i hd.le
  have ht : 0 < L * ∑ j, tip j := by
    rw [sum_orbitTip]
    exact mul_pos hL (add_pos_of_pos_of_nonneg hd
      (Finset.sum_nonneg (fun j _ => hk.nonneg j)))
  let cap := d * (J.lower * (2*c))
  have hF : (∑ j, tip j) * (J.lower * c) ≤ cap := by
    rw [sum_orbitTip]
    exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl hd') hc).trans_eq (by unfold cap; ring)
  have := BTMetric.rankCC Y
  obtain ⟨ε',hε',he⟩ : ∃ ε' : ℝ, 0 < ε' ∧ η * BT.mass Y + BT.mass Z * ε' ≤ ε := by
    have hZ : 0 < BT.mass Z + 1 := add_pos_of_nonneg_of_pos BT.mass_nonneg zero_lt_one
    have he := div_pos (sub_pos.mpr hε) hZ
    refine ⟨_,he,add_le_of_le_sub_left ?_⟩
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le).trans_eq
      (mul_div_cancel₀ _ hZ.ne')
  obtain ⟨r,_,hr,hsh,hcatch⟩ := hs
  have hund := hf.rates_funds ha
  obtain ⟨D,_,bound⟩ := hsh.gap_bound hcatch hund htip ht hF hε'
  obtain ⟨H,hH⟩ := exists_gt (max 0 (max cap (D * (J.lower*c))))
  obtain ⟨h0,hcap,hD⟩ := (max_lt_iff.trans (and_congr Iff.rfl max_lt_iff)).mp hH
  have hb := (bound _ (barrier (M := M) h hr ha hf hL h0 hD.le)).trans he
  refine ⟨H,h0,fun x => ?_,_,hb, fun s _ _ => display h hr ha hg hslot_zero ht hd _ _
    (hund.receipt_speed htip) (payout_le_receipt hd.le hδ) s⟩
  exact (payout_le_receipt hd.le hδ x).trans ((sub_le_self _
    (mul_nonneg hd.le ((hg.rates_funds ha).nonneg i x))).trans
      ((hund.receipt_le htip x).trans (hF.trans hcap.le)))

lemma ReedBank.trial (hs : ReedBank A V P Qx Qy slot M k L J)
    (h : Blends A V P Qx Qy Q) (hk : GraphKernel k) (hL : 0 < L)
    (hslot_zero : slot 0 = ⊥)
    (hY : BT.mass Y = 1) :
    CouponTrial A V slot M Q k w L J a := by
  intro i
  obtain ⟨d,hd,hd',hr⟩ := hs i
  refine ⟨d,hd.le,?_⟩
  intro f g hf hg _ δ hδ ε hε
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  obtain ⟨c,hc⟩ := exists_gt (a j)
  have hc0 := (hf.bound_nonneg j).trans_lt hc
  have ha : ∀ k, a k ≤ c := fun k => (hj k (Finset.mem_univ _)).trans hc.le
  filter_upwards [hr c hc0 _ (half_pos hε), mesh_le J] with I hs hI
  apply reed_trial h hk ha hL (hf.subband hI) (hg.subband hI) _ hd hd' hs hδ
  · rw [hY,mul_one]
    exact mul_lt_mul_of_pos_right (half_lt_self hε)
      (div_pos (tile_pos _) (Nat.cast_pos.mpr Nat.card_pos))
  · rwa [stamp_zero]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
