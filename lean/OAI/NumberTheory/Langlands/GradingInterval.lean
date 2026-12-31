module

public import OAI.NumberTheory.Langlands.GradeSys.Rect
public import OAI.NumberTheory.Langlands.RankedInterval
import Mathlib.Tactic.Linarith

/-!
# Interval windows

Given rectangular endpoints, form the interval grade system uniformly over widths.
The prefix here is the restriction of the original prefix (computed via
`RankIcc.cut`, i.e., intersect then project).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

theorem RankIcc.rk_intersect_cut {L : Type*} [Lattice L] [Ranked L]
    {a b : L} {h : a ≤ b} (x : RankIcc h) (y : L) :
    rk (x ⊓ cut h y) = rk (x.val ⊓ y) - rk (a ⊓ y) := by
  rw [rk_eq, val_inf, val_cut, sup_comm, inf_comm, sup_inf_assoc_of_le _ x.lower,
    inf_assoc, inf_eq_right.mpr x.upper]
  have he := rk_sup_add_rk_inf a (y ⊓ x.val)
  rw [inf_comm y, ← inf_assoc, inf_eq_left.mpr x.lower] at he
  rw [inf_comm y]
  linarith

namespace GradeSys

variable (S : GradeSys)
  {lo hi : ∀ w, S.win w} (hl : S.Rect lo) (hh : S.Rect hi)
  (hle : ∀ w, lo w ≤ hi w)
  {w v : PosReal} {a : ℝ}

include hl hh in
theorem val_cut_layer (h : Fits w a v) (x : RankIcc (hle w)) :
    (RankIcc.cut (hle v) (S.layer a v x.val)).val = S.layer a v x.val := by
  have h₁ := S.layer_mono h x.lower
  have h₂ := S.layer_mono h x.upper
  rw [hl h] at h₁
  rw [hh h] at h₂
  rw [RankIcc.val_cut, inf_eq_left.mpr h₂, sup_eq_left.mpr h₁]

/-- System on `[lo, hi]`. -/
@[reducible]
def interval : GradeSys where
  win w := ⟨RankIcc (hle w)⟩
  mass := rk (hi 1) - rk (lo 1)
  rk_top w := calc
    _ = rk (hi w) - rk (lo w) := rfl
    _ = _ := by rw [hl.rk_eq w 1, hh.rk_eq w 1]
  pref w t := RankIcc.cut (hle w) (S.pref w t)
  pref_mono w := (RankIcc.cut_mono _).comp (S.pref_mono w)
  pref_zero w := RankIcc.ext (by simp)
  pref_full w := RankIcc.ext (by simp [sup_eq_left.mpr (hle w)])
  layer a v x := RankIcc.cut (hle v) (S.layer a v x.val)
  layer_top h := RankIcc.ext ((val_cut_layer S hl hh hle h ⊤).trans (hh h))
  layer_mono h _ _ hx := RankIcc.cut_mono _ (S.layer_mono h hx)
  layer_refl x := by rw [layer_refl, RankIcc.cut_val]
  layer_layer h h' x := by rw [val_cut_layer S hl hh hle h, S.layer_layer h h']
  layer_anti h h' hab x := RankIcc.cut_mono _ (S.layer_anti h h' hab x.val)
  len_layer {w a v} h x := by
    rw [RankIcc.rk_intersect_cut, RankIcc.rk_intersect_cut, RankIcc.rk_eq,
      val_cut_layer S hl hh hle h, mul_sub, S.len_layer h]
    have he := S.len_layer h (lo w)
    rw [hl h] at he
    linarith only [he]

theorem mass_interval (w : PosReal) :
    (S.interval hl hh hle).mass = rk (hi w) - rk (lo w) :=
  ((S.interval hl hh hle).rk_top w).symm

theorem val_layer_interval (h : Fits w a v) (x : RankIcc (hle w)) :
    ((S.interval hl hh hle).layer a v x).val = S.layer a v x.val :=
  S.val_cut_layer hl hh hle h x

theorem pref_interval (w : PosReal) (t : ℝ) :
    (S.interval hl hh hle).pref w t = RankIcc.cut (hle w) (S.pref w t) := rfl

/-- Passing to the quotient only: project-after-layer ≤ layer-after-project. -/
theorem cut_layer_le (h : Fits w a v) {x : S.win w} (hx : x ≤ hi w) :
    RankIcc.cut (hle v) (S.layer a v x) ≤
      (S.interval hl hh hle).layer a v (RankIcc.cut (hle w) x) :=
  RankIcc.cut_mono _ (S.layer_mono h (by
    rw [RankIcc.val_cut, inf_eq_left.mpr hx]
    exact le_sup_left))

/-- Passing to the subobject only: layer-after-restrict ≤ restrict-after-layer. -/
theorem layer_cut_le (h : Fits w a v) {x : S.win w} (hx : lo w ≤ x) :
    (S.interval hl hh hle).layer a v (RankIcc.cut (hle w) x) ≤
      RankIcc.cut (hle v) (S.layer a v x) :=
  RankIcc.cut_mono _ (S.layer_mono h (sup_le inf_le_left hx))

end OAI.NumberTheory.Langlands.GradeSys
