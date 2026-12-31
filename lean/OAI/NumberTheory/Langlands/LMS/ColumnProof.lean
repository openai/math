module

public import OAI.NumberTheory.Langlands.LMS.Builder
public import OAI.NumberTheory.Langlands.LMS.JAPI
public import OAI.Geometry.Langlands.DilationRecognition
import OAI.NumberTheory.Langlands.ColumnRect
import OAI.NumberTheory.Langlands.CylinderSwap
import OAI.NumberTheory.Langlands.Arrows.Atlas.Tracks
import OAI.NumberTheory.Langlands.AR.Hom.HomBasic

/-!
# Stage cylinder theorem
-/

namespace OAI.NumberTheory.Langlands.LMS

open Geometry.Langlands

open Arrows Rows
open scoped Ac

namespace Stage

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ}
variable [AtlasTheory] [AtlasTheorem] [Scene.LiftTheorem] [AR.FillTheorem]
variable (U : Stage C n)
variable {h : Grade C} (g : Grade C) (P : block h)

theorem validProof [RecognitionAPI.{0}] [JTheory.{0}]
    (hr : U.ht.Rect) (hP : blockDim P = 1) :
    (U.column g P).Valid where
  unit := (U.len_gen P).trans hP
  scales := hP ▸ U.leftCyl_scales g P
  right_inf X u v := (U.rightCyl_scales X h).genSub_inf u v
  rightWin_inf _ X _ _ u v := (U.rightCyl_scales X h).winSub_inf u v
  sb_right X u := by
    rw [U.len_gen]
    exact (U.rightCyl_scales X h).genSub_sb u
  sb_rightWin _ X _ _ u := by
    rw [U.len_gen]
    exact (U.rightCyl_scales X h).winSub_sb u
  right_naturality {X Y} f u := by
    have t := (U.rightCyl X h).tracks_ar.sends (U.rightCyl Y h).tracks_ar
      (U.rightCyl_sends f h)
    exact t.gen u
  rightWin_sp i X u a b := (U.rightCyl_scales X h).sp i u a b
  rightWin_push _ X _ _ _ _ ha hb u := (U.rightCyl_scales X h).winSub_push_ch ha hb u
  rightWin_pull _ X _ _ _ _ ha hb u := (U.rightCyl_scales X h).winSub_pull_ch ha hb u
  rect u v := U.len_rect u v
  rect_left i _ u _ _ v := U.len_rect_left i u v
  rect_right i _ _ _ u v := U.len_rect_right i u v
  d_rect {_} u {v} hv := by
    have t := U.d_rect_ar hr u v
    rw [hv, mul_zero, add_zero] at t
    rw [mul_comm]
    exact t
  gate_refl X := (blockTensor g h).map_aid X P
  gate_trans e f X := ((blockTensor g h).left X).map_seq e.hom f.hom
  gate_right e X v := ((U.rightCyl_scales X h).genSub_push e.hom v).symm
  gate_rightWin e _ X _ _ v := ((U.rightCyl_scales X h).winSub_push e.hom v).symm

theorem swapProof :
    (U.column g P).CanSwap (U.column (g*h) P) := by
  have p := (U.leftCyl g P).tracks_ar.seq (U.leftCyl (g*h) P).tracks_ar
  let s := p.cell p (U.flip_sends g P P)
  refine ⟨s, ?_, ?_, ?_⟩
  · have inv : s.row.seq s.row = .id _ := by
      ext X
      exact blockFlip_invol X P P
    exact s.isIso_of_inverse_row (U.table g).filled_ar p.exact p.exact s inv inv
  · intro X u
    apply (U.table (g*h*h)).gen.indicators.lens.read_injective (X :=
      blockTensor _ _ (blockTensor g h X P) P)
    change _ = (U.table (g*h*h)).gen.indicators.lens.read
      ((U.rightCyl (blockTensor g h X P) h).ar.genSub u)
    refine ((U.table (g*h*h)).gen.indicators.lens.read_tr (blockFlip X P P)
      ((U.leftCyl (g*h) P).ar.genSub ((U.rightCyl X h).ar.genSub u))).trans ?_
    rw [(U.leftCyl (g*h) P).tracks_ar.read_genSub, (U.rightCyl X h).tracks_ar.read_genSub,
      (U.rightCyl (blockTensor g h X P) h).tracks_ar.read_genSub]
    exact U.generic.flip_right X ((U.table h).gen.indicators.lens.read u) P
  · intro X e
    have t := blockFlip_nat (aid X) e.hom (aid P)
    rw [BiAF.map_aid] at t
    exact t

end Stage

public theorem columnProof [RecognitionAPI.{0}] [JTheory.{0}] : ColumnTheorem where
  valid U hr _ g P hP := U.validProof g P hr hP
  swap U _ g P := U.swapProof g P

end OAI.NumberTheory.Langlands.LMS
