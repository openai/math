module

public import OAI.NumberTheory.Langlands.LMS.Stage
public import OAI.NumberTheory.Langlands.LMS.Solar.SunBridge
public import OAI.NumberTheory.Langlands.LMS.HeightAPI
public import OAI.NumberTheory.Langlands.EN.IsHN
public import OAI.NumberTheory.Langlands.EN.GoodCost
import OAI.NumberTheory.Langlands.EN.AugCost
import OAI.NumberTheory.Langlands.SunJ

/-!
# Stage costs meet entropy cost hypotheses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN

variable {C : Ac.{0}} [Tensor C] [Rows C] {V : Type} {n : V → ℝ}
  (S : Stage C n) {A : Row C}

theorem h_nonneg (x : S.G A) : 0 ≤ S.ht.h x := by
  simpa only [Height.h, EReal.neg_nonneg] using S.neutral.nonpos x

theorem h_zero (A) : S.ht.h (0 : S.G A) = 0 := by simp [Height.h, S.ht.d_zero]

theorem h_shift (x : S.G A) (t : ℝ) : S.ht.h (shift x t) = S.ht.h x := by
  simp [Height.h, S.ht.d_shift, S.neutral.top_zero]

theorem h_dilate (x : S.G A) {c : ℝ} (hc : 0 ≤ c) : S.ht.h (dilate c x) = ↑c * S.ht.h x := by
  rw [Height.h, Height.h, S.ht.d_dilate _ hc, mul_neg]

theorem h_lsc (A) : LowerSemicontinuous (S.ht.h (A := A)) := by
  intro x b hb
  have neg (a : EReal) : b < -a ↔ a < -b := by rw [← EReal.neg_lt_neg_iff, neg_neg]
  exact (S.ht.usc A x _ ((neg _).mp hb)).mono (fun _ => (neg _).mpr)

abbrev sunFamily (A) (p : RefSite V) := (S.sun p).sunMap A

theorem J_gen (x y : S.G A) : S.J .gen x y = pairing x y :=
  SunMap.J_id ..


variable [JTheory.{0}]

theorem J_eq (p : RefSite V) (x : S.G A) (z : S.sys p A) :
    S.J p x z = (S.sun p).J x z :=
  Solar.sunMap_J ..

theorem J_loc (v : V) (x : S.G A) (z : S.L v A) :
    S.J (.loc v) x z = (S.R v).J x z := S.J_eq ..

theorem neg_baseCost (s : Finset V) (z : ∀ v, S.L v A) (x : S.G A) :
    -baseCost n S.ht.h (fun v => S.sunFamily A (.loc v)) s z x = S.ht.adj s z x := by
  change -(S.ht.h x - ↑(∑ v ∈ s, n v * S.J (.loc v) x (z v))) = _
  rw [EReal.neg_sub (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)),
    Height.h, neg_neg]
  simp only [S.J_loc]
  rfl

variable [HaveHeight.{0,0}]

theorem goodHeight (A : Row C) : GoodHeight n S.ht.h (S.sunFamily A) where
  wt_nonneg v := (S.pos v).le
  nonneg := S.h_nonneg
  zero := S.h_zero _
  lsc := S.h_lsc _
  hom _ _ hc := S.h_dilate _ hc.le
  convex := by
    intro s z x a hx y b hy t ht ht'
    have iff (u) (c : ℝ) : baseCost n S.ht.h (fun v => S.sunFamily A (.loc v)) s z u ≤ ↑c ↔
        ↑(-c) ≤ S.ht.adj s z u := by
      rw [← EReal.neg_le_neg_iff, S.neg_baseCost, EReal.coe_neg]
    rw [iff] at hx hy ⊢
    rw [neg_add, ← mul_neg, ← mul_neg]
    exact S.ht.laws.adj_concave s z hx hy ht ht'
  concaveGen z := by
    change S.G A at z
    change GeoConcaveOn _ (fun x => S.J .gen x z)
    simp only [S.J_gen]
    exact GoodCost.geoConcaveOn_pairing _

variable {r : RefSpec V} (hr : r.Valid n) (z : S.Refs r A)
include hr

theorem goodCost : GoodCost (S.cost r z) :=
  (S.goodHeight A).goodCost_aug hr z

theorem isHN : IsHN (S.cost r z) (S.minimizer r z) :=
  (S.goodHeight A).isHN_aug hr z

theorem norm_minimizer :
    dist (S.minimizer r z) 0 ≤ ∑ i, r.w i * dist (z i) 0 :=
  (S.goodHeight A).norm_hn_aug hr z

end OAI.NumberTheory.Langlands.LMS.Stage
