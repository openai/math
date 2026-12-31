module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Blend
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.FirePush
import OAI.NumberTheory.Langlands.SbScoreCoherence
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Blending reverses to independent addition of responses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

open Arith Bundle Panel

private theorem tensor_bound (x : L.Pan s i) (y : L.Pan s j) (t u : ℝ) :
    (x.tensor y).comb.gt (t+u) ≤
      (x.comb.gt t).tensor ⊤ ⊔ Sb.tensor ⊤ (y.comb.gt u) := by
  rw [comb_tensor, Score.gt_tensor]
  refine iSup_le fun a => iSup_le fun b => iSup_le fun h => ?_
  rcases lt_or_ge t a with h' | h'
  · exact le_sup_of_le_left (Sb.tensor_mono (Score.ge_le_gt _ h') le_top)
  · exact le_sup_of_le_right (Sb.tensor_mono le_top (Score.ge_le_gt _ (by linarith)))

variable (x : L.Cut X i) (y : L.Cut X j) (z : L.Cut X (i.prod j))
  (e : L.blend X.side (L.facet X.side x) (L.facet X.side y) = L.facet X.side z)

include e

private theorem flash_rect (t u : ℝ) :
    (field c b).push (.left i j) ((L.flash x).ge t) ⊓
      (field c b).push (.right i j) ((L.flash y).ge u) ≤ (L.flash z).ge (t+u) := by
  rw [← L.mirror_le X.side]
  refine le_trans ?_ (sup_le ((L.mirror_le _).mpr inf_le_left)
    ((L.mirror_le _).mpr inf_le_right))
  rw [flash_comb, ← e, blend, WireSys.ArithModel.panIso, comb_gt_move,
    WireSys.ArithModel.tenPan, comb_gt_move, neg_add]
  have hx := L.flash_comb x t
  have hy := L.flash_comb y u
  unfold mirror at hx hy ⊢
  rw [raw_push, raw_push, b.coach_left, b.coach_right, (L.r _).M.cut_map, (L.r _).M.cut_cyl,
    hx, (L.r _).M.cut_map, (L.r _).M.cut_lcyl, hy, ← Mor.push_sup, ← Mor.push_sup]
  exact Mor.push_mono _ (Mor.push_mono _ (L.tensor_bound X.side _ _ _ _))

theorem blend_flash :
    L.flash z = (field c b).run (.left i j) (L.flash x) +
      (field c b).run (.right i j) (L.flash y) := by
  symm
  apply Score2.ext
  apply congrArg Score.ge
  apply Score.eq_of_le_of_mean_ge (Score2.l2 _ |>.l1) (Score2.l2 _ |>.l1)
  · rw [Score.le_iff_gt]
    intro v
    rw [Score2.toScore_add, Score.gt_add]
    refine iSup_le fun p => iSup_le fun h => ?_
    rw [Rack.ge_run, Rack.ge_run]
    exact (L.flash_rect x y z e ..).trans (Score.ge_le_gt _ h)
  · rw [Score2.toScore_add, Score.mean_add (Score2.l2 _ |>.l1) (Score2.l2 _ |>.l1),
      Rack.mean_run, Rack.mean_run, flash_mean, flash_mean, flash_mean,
      ← L.colen_rk, ← L.colen_rk, ← L.colen_rk, ← e, colen_blend]

theorem blend_fire :
    L.fire z = (field c b).run (.left i j) (L.fire x) +
      (field c b).run (.right i j) (L.fire y) := by
  unfold fire
  rw [L.blend_flash x y z e, Rack.run_scale, Rack.run_scale]
  apply Score2.ext
  apply congrArg Score.ge
  rw [Score2.toScore_scale, Score2.toScore_add, Score.add_scale]
  rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
