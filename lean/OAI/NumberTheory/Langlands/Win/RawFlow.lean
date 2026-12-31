module

public import OAI.NumberTheory.Langlands.Win.Raw
public import OAI.NumberTheory.Langlands.Shares
import OAI.NumberTheory.Langlands.Win.WinStrict
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Flows in raw windows

A sample transfer between two widths on a persisting object;
cf. `GradeSys.Flow`, but without any need to normalize lengths,
or even to specify a length rate. We show such transfers restrict to
subwindows and descend to quotients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Win

open scoped Ac

variable {C : Ac.{0}} [Abel C] [Measured C] {X Y : Win C}

/-- Sample transfer on raw windows. -/
structure RawFlow (X : Win C) (w v : PosReal) (B : Shares) where
  map : (B → Raw X w) → Raw X v
  mono : Monotone map
  length (x) : rk (map x) = v.val / w.val * B.avg (fun i => rk (x i))
  total : B.total = 1
  le : v.val ≤ w
  const_le (x) : map (fun _ => x) ≤ (X.ch 0 v 0 w).pull x
  map_edge {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    map (fun _ => edge X w (w * t)) = edge X v (v * t)

variable {w v : PosReal} {B : Shares} {r s : ℝ}

theorem Law.rk_edge (hx : Law X r) {t : ℝ} (ht : 0 ≤ t) (hw : t ≤ w) :
    rk (edge X w t) = t * r := by
  rw [edge, Mor.push_top]
  change (Langlands.len C).rk (X.ch 0 t 0 w) = _
  rw [Length.rk_monic _ (hx.cut ht hw).monic, hx.len ht, sub_zero]

namespace RawFlow

variable (F : RawFlow X w v B)

private theorem gap_bot {W : C} (x : Sb W) : gap x ⊥ = rk x := by
  rw [gap, inf_bot_eq, Sb.rk_bot, sub_zero]

theorem gap_eq {x y} (h : y ≤ x) :
    gap (F.map x) (F.map y) = v.val / w.val * B.avg (fun i => gap (x i) (y i)) := by
  rw [gap, inf_eq_right.mpr (F.mono h), F.length, F.length, ← mul_sub]
  simp only [gap, fun i => inf_eq_right.mpr (h i), Shares.avg, mul_sub, Finset.sum_sub_distrib]

theorem gap_le (x y) :
    gap (F.map x) (F.map y) ≤ v.val / w.val * B.avg (fun i => gap (x i) (y i)) := by
  refine (gap_anti_right (F.mono (inf_le_right (a := x))) _).trans ?_
  rw [F.gap_eq inf_le_left]
  simp only [Pi.inf_apply, gap, inf_left_idem, le_refl]

theorem map_const_rk (x) :
    rk (F.map (fun _ => x)) = v.val / w.val * rk x := by
  rw [F.length, B.avg_const, F.total, one_mul]

private theorem scale (w v : PosReal) (r : ℝ) :
    v.val / w.val * (w.val * r) = v.val * r := by
  field_simp [w.property.ne']

theorem map_strict {S : ∀ a b, Sb (X a b)} (h : Strict X S s) :
    F.map (fun _ => S 0 w) = S 0 v := by
  refine eq_of_le_of_rk_ge ?_ ?_
  · simpa only [h.pull v.property.le F.le] using F.const_le (S 0 w)
  · rw [F.map_const_rk, Sb.rk_eq, Sb.rk_eq, h.len v.property.le,
      h.len w.property.le, sub_zero, sub_zero, scale]

private theorem bounds (w : PosReal) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ w.val * t ∧ w.val * t ≤ w :=
  ⟨mul_nonneg w.property.le ht, mul_le_of_le_one_right w.property.le ht'⟩

private theorem edge_rank (hy : Law Y s) (hB : B.total = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    v.val / w.val * B.avg (fun _ => rk (edge Y w (w * t))) =
      rk (edge Y v (v * t)) := by
  rw [B.avg_const, hB, one_mul, hy.rk_edge (bounds w ht ht').1 (bounds w ht ht').2,
    hy.rk_edge (bounds v ht ht').1 (bounds v ht ht').2,
    mul_assoc w.val, mul_assoc v.val, scale]

section Pull

variable (hx : Exact X) (hy : Law Y s) (f : Mor Y X) (hf : ∀ a b, (f.seg a b).Monic)

include hx hy hf

private theorem restrict (y : B → Raw Y w) :
    F.map (fun i => (f.seg 0 w).push (y i)) ≤ (f.seg 0 v).range := by
  have h := hy.strict_of_range hx ((monic_iff f).mpr hf) (fun _ _ => rfl)
  rw [← F.map_strict h]
  exact F.mono (fun i => by rw [← Mor.push_top]; exact Mor.push_mono _ le_top)

omit hx hy in
private theorem rk_push_monic (u : PosReal) (z : Raw Y u) :
    rk ((f.seg 0 u).push z) = rk z := by
  rw [← gap_bot, Mor.gap_gc, Mor.pull_bot, (hf _ _).ker, gap_bot]

private theorem pull_rank (y : B → Raw Y w) :
    rk ((f.seg 0 v).pull (F.map (fun i => (f.seg 0 w).push (y i)))) =
      v.val / w.val * B.avg (fun i => rk (y i)) := by
  rw [← rk_push_monic f hf, Mor.push_pull, inf_eq_left.mpr (F.restrict hx hy f hf y),
    F.length]
  simp only [rk_push_monic f hf]

/-- Restrict to a subwindow. -/
def pull : RawFlow Y w v B where
  map y := (f.seg 0 v).pull (F.map (fun i => (f.seg 0 w).push (y i)))
  mono _ _ h := Mor.pull_mono _ (F.mono (fun i => Mor.push_mono _ (h i)))
  length := by exact F.pull_rank hx hy f hf
  total := F.total
  le := F.le
  const_le y := by
    refine (Mor.pull_mono _ (F.const_le _)).trans ?_
    rw [← Mor.seq_pull, ← f.seg_nat le_rfl F.le, Mor.seq_pull, (hf _ _).pull_push]
  map_edge {t} ht ht' := by
    have he (u) := pull_edge hy.toExact hx f (hf _ _) (bounds u ht ht').1 (bounds u ht ht').2
    refine eq_of_le_of_rk_ge ?_ ?_
    · rw [← he v, ← F.map_edge ht ht']
      refine Mor.pull_mono _ (F.mono (fun _ => Mor.push_le_iff.mpr ?_))
      rw [he w]
    · rw [F.pull_rank hx hy f hf, edge_rank hy F.total ht ht']

theorem push_pull (y : B → Raw Y w) :
    (f.seg 0 v).push ((F.pull hx hy f hf).map y) =
      F.map (fun i => (f.seg 0 w).push (y i)) := by
  rw [pull, Mor.push_pull, inf_eq_left.mpr (F.restrict hx hy f hf y)]

theorem pull_le (x : B → Raw X w) :
    (F.pull hx hy f hf).map (fun i => (f.seg 0 w).pull (x i)) ≤
      (f.seg 0 v).pull (F.map x) := by
  rw [← Mor.push_le_iff, F.push_pull hx hy f hf]
  exact F.mono (fun _ => Mor.push_le_iff.mpr le_rfl)

end Pull

section Push

variable (hx : Law X r) (hy : Law Y s) (f : Mor X Y) (hf : ∀ a b, (f.seg a b).Epic)

include hx hy hf

private theorem push_rank (y : B → Raw Y w) :
    rk ((f.seg 0 v).push (F.map (fun i => (f.seg 0 w).pull (y i)))) =
      v.val / w.val * B.avg (fun i => rk (y i)) := by
  have h := hy.strict_of_ker hx ((epic_iff f).mpr hf) (fun _ _ => rfl)
  rw [← gap_bot, Mor.gap_gc, Mor.pull_bot, ← F.map_strict h,
    ← Mor.pull_bot, F.gap_eq (fun _ => Mor.pull_mono _ bot_le)]
  simp only [← Mor.gap_gc, (hf _ _).push_pull, gap_bot]

/-- Descend to a quotient. -/
def push : RawFlow Y w v B where
  map y := (f.seg 0 v).push (F.map (fun i => (f.seg 0 w).pull (y i)))
  mono _ _ h := Mor.push_mono _ (F.mono (fun i => Mor.pull_mono _ (h i)))
  length := by exact F.push_rank hx hy f hf
  total := F.total
  le := F.le
  const_le y := by
    rw [Mor.push_le_iff, ← Mor.seq_pull, ← f.seg_nat le_rfl F.le, Mor.seq_pull]
    exact F.const_le _
  map_edge {t} ht ht' := by
    have he (u) := push_edge f (hf _ _) (bounds u ht ht').2
    refine (eq_of_le_of_rk_ge ?_ ?_).symm
    · rw [← he v, ← F.map_edge ht ht']
      refine Mor.push_mono _ (F.mono (fun _ => Mor.push_le_iff.mp ?_))
      rw [he w]
    · rw [F.push_rank hx hy f hf, edge_rank hy F.total ht ht']

theorem le_push (x : B → Raw X w) :
    (f.seg 0 v).push (F.map x) ≤
      (F.push hx hy f hf).map (fun i => (f.seg 0 w).push (x i)) :=
  Mor.push_mono _ (F.mono (fun _ => Mor.push_le_iff.mp le_rfl))

theorem gap_push (x : B → Raw X w) (y : Raw X v) :
    gap ((f.seg 0 v).push y) ((F.push hx hy f hf).map (fun i => (f.seg 0 w).push (x i))) ≤
      gap y (F.map x) :=
  (gap_anti_right (F.le_push hx hy f hf x) _).trans (Mor.gap_push ..)

end Push
end RawFlow
end OAI.NumberTheory.Langlands.Win
