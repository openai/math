module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Mark
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Degree.HNMean

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Activation
public import OAI.NumberTheory.Langlands.Score.ScoreBounds

import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.RankedMoments

import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Firing a slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

variable (x : L.Cut X i)

theorem mark_upper (d : Spot c b i) :
    L.mark X.side x d ≤ ↑(X.mass * rk (x ⊓ L.spatter X d) : ℝ) := by
  rw [mark_eq]
  exact add_le_of_nonpos_left ((L.toll X.side).nonpos d)

theorem mark_total : (L.mark X.side x).total = X.mass * rk x := by
  rw [Degree.total,mark_top,colen_rk,EReal.toReal_coe]

theorem flash_range' : (L.mark X.side x).hn.InRange 0 X.mass := by
  refine ⟨(Degree.constant_le_hn_iff ..).mpr (fun d => (L.mark_upper x d).trans ?_),
    (Degree.hn_le_constant_iff ..).mpr (fun d => (L.mark_upper x d).trans ?_)⟩
  · rw [zero_mul, sub_zero, mark_total, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_left (rk_mono inf_le_left) X.mass_nonneg
  · rw [EReal.coe_le_coe_iff]
    refine (mul_le_mul_of_nonneg_left (rk_mono inf_le_right) X.mass_nonneg).trans ?_
    rw [rk_spatter, ← mul_assoc, L.law.mul_slot_rank]

def flash : (field c b).Flag i :=
  ⟨(L.mark X.side x).hn, (L.flash_range' x).l2⟩

def fire : (field c b).Flag i := (L.flash x).scale X.mass⁻¹

theorem flash_eq : (L.flash x).toScore = (L.mark X.side x).hn := rfl

theorem flash_range : (L.flash x).InRange 0 X.mass := L.flash_range' x

theorem flash_mean : (L.flash x).mean = X.mass * rk x := by
  rw [flash_eq,Degree.mean_hn,mark_total]

theorem fire_range (h : 0 < X.mass) : (L.fire x).InRange 0 1 := by
  have k := (L.flash_range x).scale (inv_nonneg.mpr h.le)
  rw [mul_zero,inv_mul_cancel₀ h.ne'] at k
  exact k

theorem fire_mean (h : 0 < X.mass) : (L.fire x).mean = rk x := by
  rw [fire, Score2.toScore_scale, Score.mean_scale _ (inv_nonneg.mpr h.le),
    flash_mean, inv_mul_cancel_left₀ h.ne']

theorem fire_ge (h : 0 < X.mass) (t : ℝ) :
    (L.fire x).ge t = (L.flash x).ge (t * X.mass) := by
  rw [fire, Score2.toScore_scale, Score.ge_scale _ (inv_pos.mpr h), div_inv_eq_mul]

theorem flash_into (m : X.Starts Y) (s : X.side = Y.side) :
    L.flash (L.base.into m x) = L.flash x :=
  Score2.toScore_injective (by rw [flash_eq,flash_eq,mark_into,s])

theorem fire_into (h : 0 < X.mass) (hy : 0 < Y.mass)
    (m : X.Starts Y) (s : X.side = Y.side) :
    L.fire (L.base.into m x) = (L.fire x).scale (X.mass/Y.mass) := by
  apply Score2.toScore_injective
  simp only [fire,L.flash_into x m s,Score2.toScore_scale]
  rw [Score.scale_scale _ (by positivity) (by positivity)]
  congr 1
  field_simp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
