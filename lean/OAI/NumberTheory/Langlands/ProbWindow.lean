module

public import OAI.NumberTheory.Langlands.BTSmoothing
public import OAI.NumberTheory.Langlands.BTProb.ProbLimit
public import OAI.NumberTheory.Langlands.Internal
public import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
BT windows at the limit, including strong representation of smoothings
and ray flags. We work with a scaled limit (distances divided by D);
smoothing window w is represented by windows of width w * D.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open _root_.Filter (Tendsto)

namespace SmoothingAPI

universe u

variable (sm : SmoothingAPI.{u})
  {X : Type u} [Lattice X] [Ranked X] [BT X] [RankCC X]
  {o : X} {r : ℝ → X} (w : PosReal)

include sm

theorem smth_self (o : X) (w : PosReal) :
    smth o w o = dilate w.val ((BTWin.system o).vertical w) := by
  rw [Score2.dilate_eq]
  apply Score2.toScore_injective
  apply Score.ext
  funext t
  rw [sm.ge_smth]
  change _ = (Score.scale _ _).ge t
  rw [Score.ge_scale _ w.property, GradeSys.ge_vertical]
  rw [sub_mul, div_mul_cancel₀ _ w.property.ne', show (1/2)*w.val = w.val/2 by ring]
  rfl

theorem smth_ray_eq (hr : IsBTRay o r) {t : ℝ} (ht : 0 ≤ t) :
    smth o w (r t) = coneAdd (smth o w o) (dilate t (rayFlag o w r)) := by
  rw [sm.smth_ray w hr ht, Score2.dilate_eq, Score2.coneAdd_eq]


theorem dist_smth_origin (o : X) (w : PosReal) (x : X) :
    dist (smth o w x) (smth o w o) = d₂ x o :=
  sm.through_origin _ _ _ _ (by simp)

theorem radius_rayFlag (hr : IsBTRay o r) : dist (rayFlag o w r) 0 = d₂ (r 1) o := by
  rw [← sm.dist_smth_origin o w, sm.smth_ray_eq w hr zero_le_one, one_dilate, dist_coneAdd_left]

theorem pairing_vertical_rayFlag (hr : IsBTRay o r) :
    pairing ((BTWin.system o).vertical w) (rayFlag o w r) = 0 := by
  rw [Score2.pairing_eq]
  exact (BTWin.system o).vertical_pair_rect (fun v => rayFlag o v r)
    (fun t _ _ _ h => sm.layer_rayFlag h hr t) _

theorem pairing_origin_rayFlag (hr : IsBTRay o r) :
    pairing (smth o w o) (rayFlag o w r) = 0 := by
  rw [sm.smth_self, pairing_dilate _ _ w.property.le, sm.pairing_vertical_rayFlag w hr, mul_zero]

theorem dist_rayFlag (hr : IsBTRay o r) {t : ℝ} (ht : 0 < t) :
    dist (dilate t⁻¹ (smth o w (r t))) (rayFlag o w r) =
      t⁻¹ * dist (smth o w o) 0 := by
  have he : dilate t⁻¹ (dilate t (rayFlag o w r)) = rayFlag o w r := by
    rw [dilate_dilate _ (inv_nonneg.mpr ht.le) ht.le, inv_mul_cancel₀ ht.ne', one_dilate]
  rw [← he, dist_dilate _ _ (inv_nonneg.mpr ht.le), sm.smth_ray_eq w hr ht.le,
    dist_coneAdd_right]

end SmoothingAPI

namespace BTProb

variable {I : Type} {U : UFrame I} {D : I → PosReal} {X : I → BTProb} {Y : BTProb}

@[reducible]
def windows (U : UFrame I) (X : I → BTProb) : GradeSeq U where
  sys i := BTWin.system (0 : X i)
  bound := ⟨1, .of_forall fun i => (X i).mass.le⟩

theorem windows_mass (U : UFrame I) (X : I → BTProb) (w : I → PosReal) :
    ((windows U X).win w).mass = 1 :=
  tendsto_nhds_unique ((windows U X).tendsto_win_mass w)
    (tendsto_const_nhds.congr (fun i => (X i).mass.symm))

theorem grades_rayFlag (sm : SmoothingAPI.{0})
    {w v : I → PosReal} (D : WidthDiv U w v) {r : ∀ i, ℝ → X i}
    (hr : ∀ᶠ i in U.f, IsBTRay 0 (r i))
    {F : ((windows U X).win w).Flags} {G : ((windows U X).win v).Flags}
    (hF : ((windows U X).win w).Rep (fun i => rayFlag 0 (w i) (r i)) F)
    (hG : ((windows U X).win v).Rep (fun i => rayFlag 0 (v i) (r i)) G) :
    (windows U X).Grades D F G :=
  (windows U X).grades_cuts D hF.cuts hG.cuts
    (fun t => hr.mono (fun _ hi _ h => sm.layer_rayFlag h hi t))

namespace Limit

open Langlands

variable (L : Limit U D X Y) (w : PosReal)

abbrev win (_ : Limit U D X Y) (w : PosReal) : CutSeq U :=
  (windows U X).win (fun i => w * D i)

def WinRep (x : (L.win w).Sec) (p : BTWin (0 : Y) w) : Prop :=
  L.Rep (fun i => (x i).val.val) p.val.val

theorem shift_width : L.Rep (fun i => shift 0 (w * D i : PosReal).val)
    (shift 0 w.val) := by
  refine L.rep_shift L.zero (tendsto_const_nhds.congr fun i => ?_)
  exact (mul_div_cancel_right₀ _ (D i).property.ne').symm

theorem clip_winRep {x p} (h : L.Rep x p) :
    L.WinRep w (fun i => BTWin.clip 0 (w * D i) (x i)) (BTWin.clip 0 w p) :=
  L.rep_sup (L.rep_inf h (L.shift_width w)) L.zero

theorem exists_winRep (p : BTWin (0 : Y) w) : ∃ x, L.WinRep w x p := by
  obtain ⟨x,hx⟩ := L.surj p.val.val
  have h := L.clip_winRep w hx
  rw [BTWin.clip_val_val] at h
  exact ⟨_, h⟩

theorem rk_winLim {x p} (h : L.WinRep w x p) :
    rk ((L.win w).lim x) = rk p := by
  apply mul_left_cancel₀ w.property.ne'
  rw [BTWin.len_eq, Y.rk_zero, sub_zero]
  refine tendsto_nhds_unique (((L.win w).tendsto_rk x).const_mul w.val)
    ((L.tendsto_rank h).congr (fun i => ?_))
  rw [div_eq_iff (D i).property.ne', mul_right_comm]
  change _ = (w * D i : PosReal).val * _
  rw [BTWin.len_eq, (X i).rk_zero, sub_zero]

theorem le_winLim {x y p} (hx : L.WinRep w x p) (hy : L.WinRep w y p) :
    (L.win w).lim x ≤ (L.win w).lim y := by
  have h : L.WinRep w (x ⊓ y) (p ⊓ p) := L.rep_inf hx hy
  rw [← gap_eq_zero, gap, ← map_inf, L.rk_winLim w hx, L.rk_winLim w h, inf_idem, sub_self]

def winSect (p : BTWin (0 : Y) w) : (L.win w).Sec :=
  (L.exists_winRep w p).choose

theorem winRep_winSect (p) : L.WinRep w (L.winSect w p) p := (L.exists_winRep w p).choose_spec

theorem winSect_eq {x p} (h : L.WinRep w x p) :
    (L.win w).lim (L.winSect w p) = (L.win w).lim x :=
  (L.le_winLim w (L.winRep_winSect w p) h).antisymm (L.le_winLim w h (L.winRep_winSect w p))

def winHom : RankHom (BTWin (0 : Y) w) (L.win w).lat where
  toFun p := (L.win w).lim (L.winSect w p)
  map_inf' p q := by
    rw [← map_inf]
    exact L.winSect_eq w (L.rep_inf (L.winRep_winSect w p) (L.winRep_winSect w q))
  map_sup' p q := by
    rw [← map_sup]
    exact L.winSect_eq w (L.rep_sup (L.winRep_winSect w p) (L.winRep_winSect w q))
  map_bot' := (L.winSect_eq w (x := ⊥) (p := ⊥) L.zero).trans (map_bot _)
  map_top' := (L.winSect_eq w (x := ⊤) (p := ⊤) (L.shift_width w)).trans (map_top _)
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' p := (L.rk_winLim w (L.winRep_winSect w p)).trans (one_mul _).symm

@[simp] theorem winHom_scale : (L.winHom w).scale = 1 := rfl

theorem winHom_lim {x p} (h : L.WinRep w x p) :
    L.winHom w p = (L.win w).lim x :=
  L.winSect_eq w h

def winFlag : Score2 (BTWin (0 : Y) w) → (L.win w).Flags :=
  (L.winHom w).mapScore2

theorem ge_winFlag (F) (t : ℝ) : (L.winFlag w F).ge t = L.winHom w (F.ge t) := rfl

theorem isometry_winFlag : Isometry (L.winFlag w) := by
  refine Isometry.of_dist_eq (fun F G => ?_)
  simpa only [winHom_scale, Real.sqrt_one, one_mul] using! (L.winHom w).d2_mapScore F G

@[simp] theorem winFlag_zero : L.winFlag w 0 = 0 :=
  Score2.toScore_injective (L.winHom w).mapScore_zero

theorem pairing_winFlag (F G) :
    pairing (L.winFlag w F) (L.winFlag w G) = pairing F G :=
  (L.isometry_winFlag w).pairing (L.winFlag_zero w) F G

theorem winFlag_vertical :
    L.winFlag w ((BTWin.system (0 : Y)).vertical w) =
      (windows U X).vertical (fun i => w * D i) := by
  refine (L.win w).flag_ext (fun t => ?_)
  rw [ge_winFlag, GradeSys.ge_vertical, GradeSeq.ge_vertical, GradeSeq.pref_lim]
  refine L.winHom_lim w (L.clip_winRep w (L.rep_shift L.zero
    (tendsto_const_nhds.congr (fun i => ?_))))
  rw [eq_div_iff (D i).property.ne', mul_assoc]
  rfl

variable (sm : SmoothingAPI.{0})
include sm

theorem winFlag_smth_zero (w : PosReal) :
    L.winFlag w (smth 0 w 0) = dilate w.val ((windows U X).vertical (fun i => w * D i)) := by
  rw [sm.smth_self, (L.isometry_winFlag w).dilate (L.winFlag_zero w), L.winFlag_vertical]

theorem ge_winFlag_smth (w : PosReal) {x p} (h : L.Rep x p) (t : ℝ) :
    (L.winFlag w (smth 0 w p)).ge t = (L.win w).lim (fun i =>
      (dilate (D i).val⁻¹ (smth 0 (w * D i) (x i))).ge t) := by
  rw [ge_winFlag, sm.ge_smth]
  have he (i) : (dilate (D i).val⁻¹ (smth 0 (w * D i) (x i))).ge t =
      BTWin.clip 0 (w * D i) (shift (x i) ((w.val / 2 - t) * (D i).val)) := by
    rw [Score2.dilate_eq]
    change (Score.scale _ _).ge t = _
    rw [Score.ge_scale _ (inv_pos.mpr (D i).property), sm.ge_smth, div_inv_eq_mul]
    have he : (w * D i : PosReal).val = w.val * (D i).val := rfl
    rw [he, sub_mul, div_mul_eq_mul_div]
  simp only [he]
  exact L.winHom_lim w (L.clip_winRep w (L.rep_shift h
    (tendsto_const_nhds.congr (fun i => (mul_div_cancel_right₀ _ (D i).property.ne').symm))))

theorem rep_smth (w : PosReal) {x p} (h : L.Strong x p) :
    (L.win w).Rep (fun i => dilate (D i).val⁻¹ (smth 0 (w * D i) (x i)))
      (L.winFlag w (smth 0 w p)) := by
  refine CutSeq.Cuts.rep ⟨fun t => ?_, fun t => ?_⟩ ?_
  · exact (Score.gt_le_ge ..).trans (L.ge_winFlag_smth sm w h.rep t).le
  · exact (L.ge_winFlag_smth sm w h.rep t).ge
  simp only [← Score2.pairing_eq]
  rw [pairing_winFlag, pairing_self, sm.radius_sq, ← dist_eq_d₂, Y.mass]
  refine ((h.tendsto_dist_zero.pow 2).add tendsto_const_nhds).congr (fun i => ?_)
  rw [pairing_self, dist_dilate_zero _ (inv_nonneg.mpr (D i).property.le), mul_pow,
    sm.radius_sq, ← dist_eq_d₂, (X i).mass,
    show (w * D i : PosReal).val = w.val * (D i).val from rfl]
  have hn := (D i).property.ne'
  field_simp

variable [CutRepAPI] [U.CI]

theorem rep_rayFlag (w : PosReal)
    {r : ∀ i, ℝ → X i} (hr : ∀ᶠ i in U.f, IsBTRay 0 (r i))
    {q : ℝ → Y} (hq : IsBTRay 0 q)
    (h : ∀ t : ℝ, 0 ≤ t → L.Strong (fun i => r i (t * (D i).val)) (q t)) :
    (L.win w).Rep (fun i => rayFlag 0 (w * D i) (r i)) (L.winFlag w (rayFlag 0 w q)) := by
  let a := dist (smth (0 : Y) w 0) 0
  let s (i) (x : X i) := dilate (D i).val⁻¹ (smth 0 (w * D i) x)
  obtain ⟨y, hy⟩ := CutRepAPI.surj (L.win w) (L.winFlag w (rayFlag 0 w q))
  have hzero : L.Strong (fun _ => 0) 0 := ⟨L.zero, by simp⟩
  have hz : Tendsto (fun i => dist (s i (0 : X i)) 0) U.f (nhds a) := by
    unfold a
    rw [← (L.isometry_winFlag w).dist_eq, L.winFlag_zero]
    exact (CutRepAPI.dist (L.rep_smth sm w hzero) (L.win w).zero_rep :)
  refine CutRepAPI.close hy (Metric.tendsto_nhds.mpr (fun ε he => ?_))
  obtain ⟨t, ht, he'⟩ : ∃ t : ℝ, 0 < t ∧ t⁻¹ * a + t⁻¹ * a < ε := by
    obtain ⟨t, ht⟩ := exists_gt (max 0 ((a + a) / ε))
    rw [max_lt_iff, div_lt_iff₀ he] at ht
    exact ⟨t, ht.1, by rw [← mul_add, inv_mul_lt_iff₀ ht.1]; exact ht.2⟩
  let z i := dilate t⁻¹ (s i (r i (t * (D i).val)))
  have hdist : Tendsto (fun i => dist (z i) (y i)) U.f (nhds (t⁻¹ * a)) := by
    unfold a
    rw [← sm.dist_rayFlag w hq ht, ← (L.isometry_winFlag w).dist_eq,
      (L.isometry_winFlag w).dilate (L.winFlag_zero w)]
    exact (CutRepAPI.dist (CutRepAPI.dilate (L.rep_smth sm w (h t ht.le))
      (tendsto_const_nhds (x := t⁻¹))) hy :)
  filter_upwards [hr, ((hz.const_mul t⁻¹).add hdist).eventually (gt_mem_nhds he')] with i hi hi'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  refine lt_of_le_of_lt (dist_triangle _ (z i) _) ?_
  have hi'' : dist (rayFlag 0 (w * D i) (r i)) (z i) = t⁻¹ * dist (s i 0) 0 := by
    unfold z s
    have nn := inv_nonneg.mpr (D i).property.le
    rw [dilate_dilate _ (inv_nonneg.mpr ht.le) nn, dist_dilate_zero _ nn, ← mul_assoc,
      ← mul_inv, dist_comm, sm.dist_rayFlag _ hi (mul_pos ht (D i).property)]
  rwa [hi'']

end OAI.NumberTheory.Langlands.BTProb.Limit
