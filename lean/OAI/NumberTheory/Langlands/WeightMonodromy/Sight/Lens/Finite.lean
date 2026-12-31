module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Lens
import OAI.NumberTheory.Langlands.GradeSys.Rect
import OAI.NumberTheory.Langlands.GradeSys.Assembly
import OAI.NumberTheory.Langlands.GradingMean
import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.GradingCutMap
import Mathlib.Tactic.LinearCombination

/-!
# Finite conveyance

For a `Flow` on active windows, bound the error in conveying
slots of passive cuts, and in conveying their join (assembly).
Two ingredients: a passive cut is conveyed exactly, and
a marker approximately. We apply a modular rank count to
deduce the corresponding estimate on their intersection.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

variable {X S : GradeSys} {G : Type} {H : ℝ} {w v : PosReal} {B C : Shares}

namespace Lens

open Combinatorics.Langlands

variable (L : Lens X S G H) (F : S.Flow w v C)

/-- A marker route decorated with passive cuts. -/
abbrev paint (M : Line G H B) (x : B → X.win w) : S.win w :=
  (L.patch M).assemble w (B.vec x)

theorem rect {x : ∀ a, X.win a} (hx : X.Rect x) :
    F.map (C.vec fun _ => L.plain.copy w (x w)) = L.plain.copy v (x v) := by
  apply eq_of_le_of_rk_ge
  · refine (F.const_le _).trans_eq ?_
    have h := Fits.start F.le
    rw [L.plain.layer_copy h, hx h]
  · rw [RankMono.rk_apply, F.scale, one_mul, C.rk_power]
    simp only [C.vec_val, L.plain.rk_copy, C.avg_const, F.total, one_mul]
    exact (hx.rk_eq _ _).le

theorem avg_eq {x : C → X.win w} {y : X.win v}
    (hc : F.map (C.vec fun s => L.plain.copy w (x s)) = L.plain.copy v y) :
    C.avg (fun s => rk (x s)) = rk y := by
  simpa only [RankMono.rk_apply, F.scale, one_mul, C.rk_power, C.vec_val, L.plain.rk_copy]
    using congrArg rk hc

/-- Carrying one slot. -/
private theorem gap_cap {Ms : C → Line G H B} {Mt : Line G H B}
    (safe : L.Safe Mt v) (j : B) {x : C → X.win w} {y : X.win v}
    (hc : F.map (C.vec fun s => L.plain.copy w (x s)) = L.plain.copy v y) :
    gap ((L.pad (Mt.mark j)).cap v y)
        (F.map (C.vec fun s => (L.pad ((Ms s).mark j)).cap w (x s))) ≤
      gap (L.spot (Mt.mark j) v)
        (F.map (C.vec fun s => (L.pad ((Ms s).mark j)).slot w)) := by
  rw [← safe.slot]
  let slots s := (L.pad ((Ms s).mark j)).slot w
  let caps s := (L.pad ((Ms s).mark j)).cap w (x s)
  let Sc := F.map (C.vec caps)
  let Ss := F.map (C.vec slots)
  let Ts := (L.pad (Mt.mark j)).slot v
  let Tc := (L.pad (Mt.mark j)).cap v y
  -- Transferred source cap inside plain copy.
  have hin : Sc ≤ L.plain.copy v y :=
    (F.map.monotone (show C.vec caps ≤ C.vec (fun s => L.plain.copy w (x s))
        from fun _ => inf_le_right)).trans_eq hc
  -- Conditional amount missing from plain.
  have hgap : gap Ss Sc ≤ rk Ts - rk Tc := by
    have fin (s : C) : gap (slots s) (caps s) ≤ (B.wt j) * (X.mass - rk (x s)) := by
      rw [← X.rk_top w, ← top_inf_eq (x s)]
      have := (L.patch (Ms s)).gap_le j w ⊤ (x s)
      change gap ((L.pad ((Ms s).mark j)).cap w ⊤) (caps s) ≤ _ at this
      rw [GradeSys.Pad.cap_top] at this
      exact this
    refine (F.map.gap_le _ _).trans ?_
    rw [F.scale, one_mul, C.gap_power]
    refine (C.avg_mono fin).trans_eq ?_
    rw [C.avg_mul, C.avg_sub, C.avg_const, F.total, one_mul, L.avg_eq F hc]
    dsimp only [Ts, Tc]
    rw [L.rk_slot, GradeSys.Pad.rk_cap, safe.ratio, L.mass, mul_sub, mul_one]
  -- Gap from target slot pays exactly the same conditional amount,
  -- then the gap from target cap.
  have ht : gap Ts Sc = (rk Ts - rk Tc) + gap Tc Sc := by
    rw [gap, gap]
    have hi : Tc ⊓ Sc = Ts ⊓ Sc := by
      change Ts ⊓ _ ⊓ Sc = _
      rw [inf_assoc, inf_eq_right.mpr hin]
    rw [hi, sub_add_sub_cancel]
  change gap Tc Sc ≤ gap Ts Ss
  linear_combination gap_triangle Ts Ss Sc + hgap - ht

/-- Ferrying a full decoration across markers. Only the target
has to be safe; add its rank loss and marker errors. -/
theorem convey (Ms : C → Line G H B) (Mt : Line G H B) (safe : L.Safe Mt v) (ε : ℝ)
    (hg : ∀ j, gap (L.spot (Mt.mark j) v)
      (F.map (C.vec fun s => (L.pad ((Ms s).mark j)).slot w)) ≤ B.wt j * ε)
    (x : C → B → X.win w) (y : B → X.win v)
    (hc : ∀ j, F.map (C.vec fun s => L.plain.copy w (x s j)) = L.plain.copy v (y j)) :
    rdist (F.map (C.vec fun s => L.paint (Ms s) (x s))) (L.paint Mt y) ≤
      2 * (B.total * ε) + ((L.patch Mt).miss v + (B.total - 1)) := by
  let A := F.map (C.vec fun s => L.paint (Ms s) (x s))
  let Y := L.paint Mt y
  change rdist A Y ≤ _
  have low : gap Y A ≤ B.total * ε := by
    let m j := (L.patch Mt).mark j v (y j)
    change gap (⨆ j, m j) A ≤ _
    rw [← Finset.sup_univ_eq_iSup, ← B.avg_const]
    refine (gap_sup_left ..).trans (Finset.sum_le_sum fun j _ => ?_)
    refine le_trans (gap_anti_right (F.map.monotone ?_) _)
      ((L.gap_cap F safe j (hc j)).trans (hg j))
    exact fun s => (L.patch (Ms s)).mark_le_assemble w (B.vec (x s)) j
  -- Rank loss now pays the reverse gap.
  have high : rk A ≤ rk (B.vec y) := by
    unfold A
    rw [RankMono.rk_apply, F.scale, one_mul, C.rk_power]
    refine (C.avg_mono (fun s =>
      (L.patch (Ms s)).rk_assemble_le w (B.vec (x s)))).trans_eq ?_
    simp only [B.rk_power, B.vec_val]
    exact (C.avg_comm B _).trans (congrArg _ (funext fun j => L.avg_eq F (hc j)))
  have loss := (L.patch Mt).loss_assemble_le v (B.vec y)
  rw [L.mass, mul_one] at loss
  change _ - rk Y ≤ _ at loss
  rw [rdist, gap, gap, inf_comm A]
  rw [gap] at low
  linear_combination high + loss + 2 * low

end Lens
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
