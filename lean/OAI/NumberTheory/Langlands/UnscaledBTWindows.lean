module

public import OAI.NumberTheory.Langlands.BTSmoothing
public import OAI.NumberTheory.Langlands.BTProb.ProbLimit
public import OAI.NumberTheory.Langlands.RankLimit
import OAI.NumberTheory.Langlands.BTProb.Limit.ProbLimitBasic
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreAlgebra
import Mathlib.Tactic.Linarith

/-!
# BT windows in unscaled ultralimits

Includes direct cut convergence for fixed-law rays, via an infimum formula.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace SmoothingAPI

universe u

variable (sm : SmoothingAPI.{u})
  {X : Type u} [Lattice X] [Ranked X] [BT X] [RankCC X]
  {o : X} (w : PosReal)

include sm

public theorem smth_self_inRange (o : X) :
    (smth o w o).toScore.InRange (-(w.val/2)) (w.val/2) := by
  constructor
  · intro t
    rw [sm.ge_smth, Score.ge_constant]
    split
    · rw [BTWin.clip_of_ge (shift_mono le_rfl (by linarith))]
    · exact bot_le
  · intro t
    rw [sm.ge_smth, Score.ge_constant]
    split
    · exact le_top
    · rw [BTWin.le_def, BTWin.val_val_clip]
      change _ ≤ o
      exact sup_le (inf_le_left.trans ((shift_mono le_rfl
        (show w.val/2 - t ≤ 0 by linarith)).trans_eq (shift_zero o))) le_rfl

omit sm in
theorem formula {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
    {V : Score L} (hV : V.InRange (-(w.val/2)) (w.val/2))
    (F : Score L) (a : ℝ) :
    F.ge a = ⨅ (t : ℝ) (_ : 0 < t), (V + F.scale t).ge (a*t - w.val/2) := by
  refine le_antisymm (le_iInf₂ fun t ht => ?_) ?_
  · have lo : (F.scale t).addConst (-(w.val/2)) ≤ V + F.scale t := by
      rw [Score.addConst_eq_add, add_comm]
      exact add_le_add hV.1 le_rfl
    simpa only [Score.ge_addConst, sub_neg_eq_add, sub_add_cancel, Score.ge_scale _ ht,
      mul_div_cancel_right₀ _ ht.ne'] using lo (a*t - w.val/2)
  · rw [F.ge_eq]
    refine le_iInf₂ fun b h => ?_
    let t := w.val / (a-b)
    have hab : 0 < a-b := sub_pos.mpr h
    have ht : 0 < t := div_pos w.property hab
    refine iInf₂_le_of_le t ht ?_
    have hi : V + F.scale t ≤ (F.scale t).addConst (w.val/2) := by
      rw [Score.addConst_eq_add, add_comm]
      exact add_le_add le_rfl hV.2
    refine (hi _).trans_eq ?_
    have e : t * (a-b) = w.val := div_mul_cancel₀ _ hab.ne'
    rw [Score.ge_addConst, Score.ge_scale _ ht, (div_eq_iff ht.ne').mpr
      (show a*t - w.val/2 - w.val/2 = b*t by linarith)]

public theorem ge_rayFlag {r : ℝ → X} (hr : IsBTRay o r) (a : ℝ) :
    (rayFlag o w r).ge a =
    ⨅ (t : ℝ) (_ : 0 < t), BTWin.clip o w (shift (r t) (w.val - a * t)) := by
  refine (formula w (sm.smth_self_inRange w o) (rayFlag o w r).toScore a).trans ?_
  refine iInf_congr fun t => iInf_congr fun ht => ?_
  rw [show w.val - a*t = w.val/2 - (a*t - w.val/2) by ring,
    ← sm.ge_smth, sm.smth_ray w hr ht.le]
  rfl

end SmoothingAPI

namespace BTProb.Limit

open Filter

variable {I : Type} {U : UFrame I} {X : I → BTProb} {Y : BTProb}
  (L : Limit U 1 X Y) (w : PosReal)

public lemma shift_const {x y} (h : L.Rep x y) (a : ℝ) :
    L.Rep (fun i => shift (x i) a) (shift y a) :=
  h.shift (by simp)

lemma clip_const {x y} (h : L.Rep x y) :
    L.Rep (fun i => (BTWin.clip 0 w (x i)).val.val) (BTWin.clip 0 w y).val.val :=
  (h.inf (L.shift_const L.zero w)).sup L.zero

lemma exists_win_const (x : ∀ i, BTWin (0 : X i) w) :
    ∃ y : BTWin (0 : Y) w, L.Rep (fun i => (x i).val.val) y.val.val := by
  have bdd : Bounded U 1 (X := X) (fun i => (x i).val.val) := by
    refine ⟨w, .of_forall fun i => ?_⟩
    simp [dist_eq_d₂]
    apply (d₂_le_of_mem_Icc ⟨(x i).val.lower, (x i).val.upper⟩
      ⟨le_rfl, (x i).val.lower.trans (x i).val.upper⟩).trans
    rw [d₂_comm, d₂_shift_self, (X i).mass, Real.sqrt_one, one_mul, abs_of_pos w.property]
  obtain ⟨y, hy⟩ := L.exists_lim bdd
  exact ⟨BTWin.clip 0 w y, by simpa only [BTWin.clip_val_val] using L.clip_const w hy⟩

lemma rank_val_const (A : BTProb) (x : BTWin (0 : A) w) :
    rk x.val.val / w.val = rk x := by
  apply (div_eq_iff w.property.ne').mpr
  rw [mul_comm, BTWin.len_eq, A.rk_zero, sub_zero]

public def winLimConst : RankLimit U (fun i => BTWin (0 : X i) w) 1 (BTWin (0 : Y) w) where
  toFun x := (L.exists_win_const w x).choose
  map_bot' := BTWin.ext ((L.exists_win_const w ⊥).choose_spec.unique L.zero)
  map_top' := BTWin.ext ((L.exists_win_const w ⊤).choose_spec.unique (L.shift_const L.zero w))
  map_inf' x z := BTWin.ext ((L.exists_win_const w (x ⊓ z)).choose_spec.unique
    ((L.exists_win_const w x).choose_spec.inf (L.exists_win_const w z).choose_spec))
  map_sup' x z := BTWin.ext ((L.exists_win_const w (x ⊔ z)).choose_spec.unique
    ((L.exists_win_const w x).choose_spec.sup (L.exists_win_const w z).choose_spec))
  nonneg := .of_forall fun _ => zero_le_one
  tendsto_rk' x := by
    simpa [rank_val_const] using
      (L.tendsto_rank (L.exists_win_const w x).choose_spec).div_const w.val

public section

lemma rep_winLimConst (x) :
    L.Rep (fun i => (x i).val.val) (L.winLimConst w x).val.val :=
  (L.exists_win_const w x).choose_spec

lemma winLimConst_eq {x : ∀ i, BTWin (0 : X i) w} {y : BTWin (0 : Y) w}
    (h : L.Rep (fun i => (x i).val.val) y.val.val) :
    L.winLimConst w x = y :=
  BTWin.ext ((L.rep_winLimConst w x).unique h)

lemma winLimConst_clip {x y} (h : L.Rep x y) :
    L.winLimConst w (fun i => BTWin.clip 0 w (x i)) = BTWin.clip 0 w y :=
  L.winLimConst_eq w (L.clip_const w h)

lemma winLimConst_surjective : Function.Surjective (L.winLimConst w) := by
  intro y
  obtain ⟨x, hx⟩ := L.surj y.val.val
  exact ⟨_, (L.winLimConst_clip w hx).trans (BTWin.clip_val_val y)⟩

theorem winLimConst_ge_rayFlag (sm : SmoothingAPI.{0})
    (f : ∀ i, ℝ → X i) (g : ℝ → Y)
    (hf : ∀ i, IsBTRay 0 (f i)) (hg : IsBTRay 0 g)
    (hfg : ∀ t : ℝ, 0 < t → L.Rep (fun i => f i t) (g t))
    (hl : ∀ i, displacement 0 (f i 1) = displacement 0 (g 1)) (a : ℝ) :
    L.winLimConst w (fun i => (rayFlag 0 w (f i)).ge a) = (rayFlag 0 w g).ge a := by
  refine eq_of_le_of_rk_ge ?_ (le_of_eq ?_)
  · rw [sm.ge_rayFlag w hg]
    refine le_iInf₂ fun t ht => ?_
    rw [← L.winLimConst_clip w (L.shift_const (hfg _ ht) _)]
    apply (L.winLimConst w).mono
    apply Eventually.of_forall
    intro i
    rw [sm.ge_rayFlag w (hf i)]
    exact iInf₂_le t ht
  · refine tendsto_nhds_unique ?_ ((L.winLimConst w).tendsto_rk _)
    refine tendsto_const_nhds.congr fun i => ?_
    rw [Pi.one_apply, one_mul, ← Score.law_real_Ici, ← Score.law_real_Ici,
      sm.law_rayFlag w hg, sm.law_rayFlag w (hf i), hl]

end

end BTProb.Limit

end OAI.NumberTheory.Langlands
