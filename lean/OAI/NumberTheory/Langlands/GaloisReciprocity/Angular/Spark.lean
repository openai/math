module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Pool.Curtain
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.LensLaw.LensAge
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PixelCrop
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel.PixelOps
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.PairD1
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Depth image comparison of activation cuts and pulses on a lens family
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}

variable {A : Alphabet}

open _root_.MeasureTheory

lemma mist_ind {X : Rack} (a b : X.Cut A) :
    mist (.ind a) (.ind b) = rdist a b := by
  change (Score.ind a).d1 (Score.ind b) = _
  rw [Score.d1_eq_integral]
  have he : (fun t => rdist ((Score.ind a).ge t) ((Score.ind b).ge t)) =
      (Set.Ioc 0 1).indicator (fun _ => rdist a b) := by
    funext t
    rcases le_or_gt t 0 with h | h
    · simp [h, Set.indicator, not_lt_of_ge h]
    rcases le_or_gt t 1 with h' | h'
    · simp [not_le_of_gt h, h, h', Set.indicator]
    · simp [not_le_of_gt h, not_le_of_gt h', Set.indicator]
  rw [he, integral_indicator measurableSet_Ioc, setIntegral_const]
  simp

def Tempo.frac (c : Tempo) (a : S.Flag A) : S.Flag A :=
  Surface.fractional c.depth (a.clip (-c.depth) c.depth)

lemma Tempo.frac_range (a : S.Flag A) : (c.frac a).InRange 0 1 := by
  have h := (a.inRange_clip (neg_le_self c.depth_pos.le)).addConst c.depth
  have hp : 0 < 2*c.depth := by tropical [c.depth_pos]
  rw [neg_add_cancel, ← two_mul] at h
  have hh := h.scale (inv_nonneg.mpr hp.le)
  rw [mul_zero, inv_mul_cancel₀ hp.ne'] at hh
  exact hh

lemma Tempo.mist_frac (a b : S.Flag A) :
    mist (c.frac a) (c.frac b) ≤ (2*c.depth)⁻¹ * mist a b := by
  have hp : 0 ≤ (2*c.depth)⁻¹ := by tropical [c.depth_pos]
  apply (mist_scale _ _ hp).trans
  exact mul_le_mul_of_nonneg_left ((mist_addConst ..).trans (mist_clip ..)) hp

lemma Tempo.rename_frac (a : S.Flag A) (g : Equiv.Perm A) :
    rename g (c.frac a) = c.frac (rename g a) := by
  simp [rename, frac, Surface.fractional, Score2.clip]

lemma Setup.spark_proj (h : Setup F C f) (x : f.Fire s S A) (i) :
    ((f.fuelPix s).proj F i).cut (h.spark x) = F.layer _ (c.frac (x i)) := by
  let px := f.fuelPix s
  change (px.proj F i).cut ((_ + px.paint F (fun i => c.frac (x i))).ge 0) = _
  rw [← Beam.ge_flag, px.proj_add h.slot, px.proj_paint h.slot]
  unfold Pixel.proj Surface.proj
  rw [h.slot.res_age]
  rfl

namespace Pool

variable (p : Pool F C f s (c.fuel s))
variable (x y : f.Fire s S A)

/-- The left operand in a pulse, specialized. -/
def flash (e : p.Edge) : (p.stage e).Flag A :=
  (p.blaze e).flag (.ind (p.h.spark x))

lemma flash_eq (e : p.Edge) :
    p.flash x e = .ind ((p.small e).left.cut (F.layer _ (c.frac (x e.2.1)))) := by
  rw [flash, Beam.flag_ind, blaze_eq, Beam.cut_comp, p.h.spark_proj]

lemma mist_flash (e : p.Edge) (g : Equiv.Perm A) :
    mist (rename g (p.flash x e)) (p.flash y e) ≤
      (2*c.depth)⁻¹ * mist (rename g (x e.2.1)) (y e.2.1) := by
  rw [flash_eq, flash_eq, rename, Rack.run_ind, mist_ind, ← Beam.cut_push,
    p.h.slot.push_layer, p.h.slot.cut_layer, p.h.slot.cut_layer]
  have hag := p.h.lens.isAge_left p.h.slot (p.edge_on e) (A := A)
  change (p.stage e).IsAge ((p.small e).left.flag _) at hag
  rw [← rename, Tempo.rename_frac,
    hag.rdist_depth _ _ (Tempo.frac_range _) (Tempo.frac_range _)]
  apply (mul_le_of_le_one_left (mist_nonneg ..) (p.stage e).rank_le_one).trans
  exact Tempo.mist_frac _ _

lemma unitPartition (X : Shape K) : X.Partition (fun _ : Unit ↦ X) where
  side _ := rfl
  mask _ := .refl X
  ae := .of_forall fun _ => by simp

/-- Absolute pulse at tower, from bank activation. -/
def pulse (z : (F.slot p.Y).Flag A) :=
  F.pulse p.d (unitPartition p.X) (p.h.spark x) z

lemma pulse_eq (z : (F.slot p.Y).Flag A) :
    p.pulse x z = ∑ i, p.area i *
      (Score2.ind ((p.left i).cut (p.h.spark x))).pair ((p.right i).flag z) := by
  unfold pulse Surface.pulse Surface.proj Surface.res
  simp only [Fintype.sum_unique, p.h.slot.crop_refl, Beam.cut_id]
  rfl

lemma pulse_one :
    p.den * rk (p.h.spark x) - p.pulse x (.constant 1) ≤ p.den * (2*p.eps) := by
  rw [pulse_eq]
  simp only [Beam.flag_constant, Score2.toScore_constant, Score2.toScore_ind,
    Score.pair_constant, Score.mean_ind, mul_one]
  rw [← div_le_iff₀' p.den_pos, sub_div, mul_div_cancel_left₀ _ p.den_pos.ne', ← p.rescale]
  rw [← neg_sub]
  exact (neg_le_abs _).trans (p.left_bal.rk_sub _)

lemma pulse_avg (z : (F.slot p.Y).Flag A) :
    p.pulse x z / p.den =
      p.avg (fun e => (p.flash x e).pair (p.seeR z e)) := by
  rw [pulse_eq, ← p.rescale, p.avg_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [(p.split i).pair_eq]
  simp only [flash, blaze, seeR, glint, Beam.flag_comp, Beam.flag_ind, Beam.cut_comp]

/-- One-sided change-of-variables estimate. -/
lemma pulse_rotate (g : p.yPix.pane → Equiv.Perm A)
    (hm : ∀ e, 0 < p.edgeWt e →
      mist (rename (g e.2.2) (x e.2.1)) (y e.2.1) ≤ c.z (-100000000))
    (z : (F.slot p.Y).Flag A) (hz : z.InRange 0 1) :
    p.pulse x z ≤
      p.pulse y (p.yPix.rotate g z) + p.den * c.z (-50000000) := by
  rw [← div_le_div_iff_of_pos_right p.den_pos, add_div,
    mul_div_cancel_left₀ _ p.den_pos.ne', pulse_avg, pulse_avg, p.seeR_rotate]
  have h := (p.avg_const (c.z_pos (-100000000)).le).trans
    (by tropical unfold [Tempo.z] [p.h.big.stock] : _ ≤ c.z (-50000000))
  apply le_trans _ (add_le_add_right h _)
  rw [← avg_add]
  apply p.avg_mono
  intro e he
  rw [← (p.stage e).pair_run (pull (g e.2.2))]
  have hz' : (rename (g e.2.2) (p.seeR z e)).InRange (-1) 1 :=
    (p.stage e).run_inRange _ ((p.glint e).flag_inRange (hz.mono (by norm_num) le_rfl))
  have hpair := (le_abs_self _).trans (Score2.abs_pair_sub_le_d1
    (rename (g e.2.2) (p.flash x e)) (p.flash y e) zero_le_one hz')
  rw [one_mul] at hpair
  apply sub_le_iff_le_add'.mp (hpair.trans _)
  apply (p.mist_flash _ _ e _).trans
  tropical unfold [Tempo.z, Tempo.depth] [hm e he, p.h.big.stock]

end Pool
end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
