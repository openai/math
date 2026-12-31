module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Carry
import OAI.NumberTheory.Langlands.RankHomLimit
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Plate.Display
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Panels
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Layer
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.SlotLaw.PrefixOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.SlotLaw.LayerStair
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Display on column slots as staircases
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

open ArithmeticIntersections GaloisReciprocity _root_.MeasureTheory Filter OrderDual

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {P : k.Peeler} {F : Surface K S} {D : LowDeck k b F}

open Arith Seat
open scoped _root_.Topology NNReal

variable {A : Alphabet} {T : Twist b A} {X Y : Shape K}
variable {I : Type} {Q : Palette S K.G I}

theorem ge_map {L : Type*} [CompleteLattice L] (d : Score L) (f : ℝ → ℝ)
    (m : Monotone f) (t : ℝ) :
    (d.map f m).ge t = ⨆ s, ⨆ (_ : t ≤ f s), d.ge s := by
  refine le_antisymm ?_ (iSup₂_le fun s hs => ?_)
  · have h (s) (hs : f s < t) : (d.map f m).ge t ≤ d.gt s := by
      apply ((d.map f m).ge_le_gt hs).trans
      rw [d.gt_map]
      exact iSup₂_le fun z hz => d.ge_le_gt (m.reflect_lt hz)
    let U := {s | t ≤ f s}
    by_cases hU : U.Nonempty
    swap
    · apply le_trans _ (bot_le (α := L))
      rw [← d.iInf_gt_eq_bot]
      exact le_iInf fun s => h s (lt_of_not_ge fun e => hU ⟨s,e⟩)
    rcases em (∀ s, t ≤ f s) with hall|hnot
    · apply le_trans (le_top (α := L))
      rw [← d.iSup_ge_eq_top]
      exact iSup_le fun s => le_iSup₂_of_le s (hall s) le_rfl
    obtain ⟨a,ha⟩ := not_forall.mp hnot
    have b : BddBelow U := ⟨a,fun s hs => (m.reflect_lt ((lt_of_not_ge ha).trans_le hs)).le⟩
    rcases le_or_gt t (f (sInf U)) with ht | ht
    · apply le_iSup₂_of_le (sInf U) ht
      rw [d.ge_eq_iInf_gt]
      exact le_iInf₂ fun s hs => h s (lt_of_not_ge fun e => hs.not_ge (csInf_le b e))
    · refine (h _ ht).trans (iSup₂_le fun s hs => ?_)
      obtain ⟨u,hu,hlt⟩ := exists_lt_of_csInf_lt hU hs
      exact le_iSup₂_of_le u hu (d.ge_antitone hlt.le)
  · rw [(d.map f m).ge_eq_iInf_gt t]
    exact le_iInf₂ fun u hu => by rw [d.gt_map]; exact le_iSup₂_of_le s (hu.trans_le hs) le_rfl

theorem layer_rows (h : F.SlotLaw) (d d' : S.Flag A) (f : ℝ → ℝ)
    (m : Monotone f) (hd : d'.toScore = d.map f m) :
    F.layer X d' = rows F X d f := by
  rw [h.layer_eq_stair, Surface.stair, rows, hd]
  simp only [ge_map]
  refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun s => ?_)
  · rw [Surface.Stair.early_rect h, ← Screen.stHom_apply]
    simp only [RankHom.map_iSup, h.into_iSup]
    refine iSup₂_le fun s hs => le_iSup_of_le s ?_
    rw [Screen.stHom_apply, ← Surface.Stair.early_rect h]
    exact inf_le_inf (Surface.Stair.early_mono h X A hs) le_rfl
  · exact le_iSup_of_le (f s) (inf_le_inf le_rfl
      (Surface.Stair.mono_st _ _ (le_iSup₂_of_le s le_rfl le_rfl)))

variable [Fintype K.G] (h : F.SlotLaw) (u : Plate) (σ : Side)
include h

public theorem panel_layer_rows (d d' : K.G → S.Flag A) (f : ℝ → ℝ)
    (m : Monotone f) (hd : ∀ g, (d' g).toScore = (d g).map f m) (g : K.G) :
    (F.proj (u.partition K σ) g).cut (u.layer F σ d') = rows F _ (d g) f :=
  (Run.panel_layer h u σ d' g).trans (layer_rows h _ _ f m (hd g))

public theorem panel_wind_rows (d : K.G → S.Flag A) {κ : ℝ} (pos : 0 < κ) (z : ℝ) (g : K.G) :
    (F.proj (u.partition K σ) g).cut ((u.wind F σ κ d).ge z) =
      rows F _ (d g) (fun t => (t-z) / κ) := by
  refine (Run.panel_ge_wind h u σ d pos z g).trans ?_
  rw [Run.depth, h.layer_clip, h.layer_eq_stair, Surface.stair, rows]
  simp only [Score2.toScore_scale, Score.ge_scale _ (inv_pos.mpr pos), Score2.toScore_addConst,
    Score.ge_addConst, div_inv_eq_mul, sub_neg_eq_add]
  refine le_antisymm (iSup_le fun t => le_iSup_of_le (t*κ + z) ?_)
    (iSup_le fun t => le_iSup_of_le ((t-z)/κ) ?_)
  · rw [add_sub_cancel_right, mul_div_cancel_right₀ _ pos.ne']
  · rw [div_mul_cancel₀ _ pos.ne', sub_add_cancel]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue
