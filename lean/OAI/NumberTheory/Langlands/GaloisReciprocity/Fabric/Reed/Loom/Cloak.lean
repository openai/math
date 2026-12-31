module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Twist
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Sail
public import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Cloaking activation by sails
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

variable (x : L.Cut X i) (w : NNReal)

theorem sail_nonpos {t : ℝ} (ht : t ≤ 0) :
    L.sail x w t = ⊥ := by
  apply bot_unique
  apply Cloud.minimal _ _ _ bot_le
  simp only [Degree.reward,Degree.bot,rk_bot,mul_zero,EReal.coe_zero,add_zero]
  exact add_nonpos ((L.r X.side).book_nonpos _)
    (EReal.coe_nonpos.mpr (mul_nonpos_of_nonpos_of_nonneg ht (rk_nonneg _)))

open Filter Topology in
theorem sail_left (t : ℝ) :
    L.sail x w t = ⨆ u : Set.Iio t, L.sail x w u := by
  have : OrderClosedTopology ((duo T).pred (A.tapeWire w ⊗ₒ b.spark i)) :=
    RankMetric.orderClosedTopology _
  obtain ⟨a,ha,_,l⟩ := Cloud.exists_limit ((L.r X.side).book _) (L.drape x w) t
  exact le_antisymm (le_of_tendsto' l (fun n => le_iSup_of_le ⟨a n,ha n⟩ le_rfl))
    (iSup_le fun u => vane_mono _ _ _ _ (le_of_lt u.property))

def cloakCut (t : ℝ) : Skin c A b i w :=
  if t ≤ X.mass then paint c (L.r X.side.flip).x w (L.sail x w t) else ⊥

theorem cloakCut_marked {t : ℝ} (ht : t ≤ X.mass) :
    L.Marked X.side.flip w (L.sail x w t) (L.cloakCut x w t) := by
  rw [cloakCut,ite_eq_left ht]
  exact paint_stroke c (by rw [swap_x]; exact L.ne _)
    (vane_const _ _ (L.ne _).symm (L.fits _ _).woven _ _)

theorem cloakCut_bot {t : ℝ} (ht : X.mass < t) : L.cloakCut x w t = ⊥ :=
  ite_eq_right ht.not_ge

theorem cloakCut_top {t : ℝ} (ht : t ≤ 0) : L.cloakCut x w t = ⊤ :=
  ((L.cloakCut_marked x w (ht.trans X.mass_nonneg)).eq (Stroke.bot ..)).mpr
    (L.sail_nonpos x w ht)

def cloakScore : Langlands.Score (Skin c A b i w) where
  ge := L.cloakCut x w
  iSup_ge_eq_top := top_unique (le_iSup_of_le 0 (L.cloakCut_top x w le_rfl).ge)
  iInf_ge_eq_bot := by
    obtain ⟨t,ht⟩ := exists_gt X.mass
    exact bot_unique (iInf_le_of_le t (L.cloakCut_bot x w ht).le)
  ge_eq t := by
    rcases le_or_gt t X.mass with ht | ht
    · rw [iInf_subtype']
      exact ((L.cloakCut_marked x w ht).eq (L.intersect _ _ _ _
        (fun u => L.cloakCut_marked x w (u.property.le.trans ht)))).mpr (L.sail_left x w t)
    · obtain ⟨u,hu,h⟩ := exists_between ht
      rw [L.cloakCut_bot x w ht]
      exact (bot_unique (iInf₂_le_of_le u h (L.cloakCut_bot x w hu).le)).symm

theorem cloakScore_range : (L.cloakScore x w).InRange 0 X.mass := by
  constructor <;> intro t <;> rw [Score.ge_constant] <;> split
  · exact (L.cloakCut_top x w ‹_›).ge
  · exact bot_le
  · exact le_top
  · exact (L.cloakCut_bot x w (not_le.mp ‹_›)).le

def cloak : Score2 (Skin c A b i w) :=
  ⟨L.cloakScore x w,(L.cloakScore_range x w).l2⟩

theorem cloak_range : (L.cloak x w).InRange 0 X.mass := L.cloakScore_range x w

theorem cloak_marked {t : ℝ} (ht : t ≤ X.mass) :
    L.Marked X.side.flip w (L.sail x w t) ((L.cloak x w).ge t) :=
  L.cloakCut_marked x w ht

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
