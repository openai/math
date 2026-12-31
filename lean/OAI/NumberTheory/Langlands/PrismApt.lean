module

public import OAI.NumberTheory.Langlands.PrismScore
public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.IsSolarOps
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import Mathlib.Topology.Order.IntermediateValue

/-!
# Prism images of ramp maps

Change of coordinates along a score is respected in the apartment
joining its image to the prism base.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

lemma IsSolar.map_apt_base
    {X Y : Type*} [Lattice X] [Ranked X] [BT X] [BT.Charted X]
    [Lattice Y] [Ranked Y] [BT Y] [BT.Charted Y] {o : X} {p : Y} {g : X → Y}
    (h : IsSolar o p g) (x : X) (f : Ramp) :
    g (BT.apt o x f) = BT.apt p (g x) f := by
  apply le_antisymm
  · apply (BT.isGLB_apt ..).2
    rintro _ ⟨s,rfl⟩
    have k := h.monotone ((BT.isGLB_apt o x f).1 (Set.mem_range_self s))
    rw [sup_comm,h.map_sup_base,h.map_shift,sup_comm] at k
    exact k
  · apply (BT.isLUB_apt ..).2
    rintro _ ⟨s,rfl⟩
    have k := h.monotone ((BT.isLUB_apt o x f).1 (Set.mem_range_self s))
    rw [inf_comm,h.map_inf_base,h.map_shift,inf_comm] at k
    exact k

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Score2

attribute [local instance] BTMetric.rankCC

variable (F : Score2 L) (f : Ramp)

lemma ge_le_apt (x) :
    F.toScore.ge x ≤ (BT.apt 0 F f).toScore.ge (f x) := by
  refine le_trans ?_ ((BT.isLUB_apt 0 F f).1 (Set.mem_range_self x) (f x))
  rw [toScore_inf,Score.ge_inf,shift_eq,shift_eq,toScore_addConst,toScore_addConst,
    Score.ge_addConst,Score.ge_addConst,toScore_zero,Score.zero_def,Score.ge_constant,
    sub_self,ite_eq_left le_rfl,top_inf_eq,sub_sub_cancel]

lemma gt_apt (s) :
    (BT.apt 0 F f).toScore.gt s = ⨆ x, ⨆ (_ : s < f x), F.toScore.ge x := by
  apply le_antisymm
  · refine iSup₂_le fun t ht => ?_
    obtain ⟨c,hc,hc'⟩ := exists_between ht
    by_cases hu : ∀ x, f x ≤ c
    · have h := BT.monotone_apt 0 F (show f ≤ .const c from hu) t
      rw [BT.apt_const,shift_eq,toScore_addConst,toScore_zero,Score.ge_addConst,
        Score.zero_def,Score.ge_constant,ite_eq_right (sub_pos.mpr hc').not_ge] at h
      exact h.trans bot_le
    by_cases hl : ∀ x, c ≤ f x
    · refine le_top.trans ?_
      rw [← F.toScore.iSup_ge_eq_top]
      exact iSup_le fun x => le_iSup₂_of_le x (hc.trans_le (hl x)) le_rfl
    obtain ⟨a,ha⟩ := not_forall.mp hl
    obtain ⟨b,hb⟩ := not_forall.mp hu
    have hab := (lt_of_not_ge ha).trans (lt_of_not_ge hb)
    obtain ⟨x,_,rfl⟩ := intermediate_value_Icc
      (f.monotone.reflect_lt hab).le f.continuous.continuousOn
      (show c ∈ Set.Icc (f a) (f b) from ⟨(lt_of_not_ge ha).le,(lt_of_not_ge hb).le⟩)
    refine ((BT.isGLB_apt 0 F f).1 (Set.mem_range_self x) t).trans ?_
    rw [toScore_sup,Score.ge_sup,shift_eq,shift_eq,toScore_addConst,toScore_addConst,
      Score.ge_addConst,Score.ge_addConst,toScore_zero,Score.zero_def,Score.ge_constant,
      ite_eq_right (sub_pos.mpr hc').not_ge,bot_sup_eq]
    exact le_iSup₂_of_le x hc (F.toScore.ge_antitone (by linarith))
  · refine iSup₂_le fun x hx => (F.ge_le_apt f x).trans (Score.ge_le_gt _ hx)

lemma toScore_apt :
    (BT.apt 0 F f).toScore = F.toScore.map f f.monotone := by
  refine Score.ext_gt fun s => ?_
  rw [gt_apt,Score.gt_map]

lemma gt_apt_scale {t : ℝ} (ht : 0 < t) (s) :
    (BT.apt 0 (F.scale t) f).toScore.gt s =
      ⨆ x, ⨆ (_ : s < f (t*x)), F.toScore.ge x := by
  rw [gt_apt]
  simp only [toScore_scale,Score.ge_scale _ ht]
  refine le_antisymm (iSup₂_le fun y hy => le_iSup₂_of_le (y/t) ?_ le_rfl)
    (iSup₂_le fun x hx => le_iSup₂_of_le (t*x) hx ?_)
  · rwa [mul_div_cancel₀ _ ht.ne']
  · rw [mul_div_cancel_left₀ _ ht.ne']

lemma ge_le_apt_scale {t : ℝ} (ht : 0 < t) (x) :
    F.toScore.ge x ≤ (BT.apt 0 (F.scale t) f).toScore.ge (f (t*x)) := by
  refine le_trans ?_ ((F.scale t).ge_le_apt f (t*x))
  rw [toScore_scale,Score.ge_scale _ ht,mul_div_cancel_left₀ _ ht.ne']

end Score2

attribute [local instance] BTMetric.rankCC

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X]
    [CompleteSpace X] {o : X}

lemma Prism.send_apt (Q : Prism L o) (F : Score2 L) (f : Ramp) :
    Q.send (BT.apt 0 F f).toScore = BT.apt o (Q.send F.toScore) f :=
  Q.isSolar.map_apt_base F f

lemma Prism.send_map_ramp (Q : Prism L o) {F : Score L} (h : F.L2) (f : Ramp) :
    Q.send (F.map f f.monotone) = BT.apt o (Q.send F) f := by
  have e := Q.send_apt ⟨F,h⟩ f
  rwa [Score2.toScore_apt] at e

end OAI.NumberTheory.Langlands
