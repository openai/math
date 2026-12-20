module
public import OAI.NumberTheory.RankCircuits.Dynamo.PulseWidth
public import OAI.NumberTheory.RankCircuits.Carillon.Unison

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

open Sync

/-- Pair of opposite log scores. -/
@[internal] def twofold (k : ℕˢ) (s : ℝˢ) :=
  duolog (wick k) (wick (k+1)) s

/-- Marker move realizing twofold score s. -/
def toggle (k : ℕˢ) (s : ℝˢ) : Move :=
  if s = 0 then 1 else strike (twofold k s)

@[simp] theorem toggle_zero (k) : toggle k 0 = 1 := by simp [toggle]

variable {k : ℕˢ} (ok : RetireOK k)

private theorem twofold_sub (k s t) :
    twofold k (t-s) = -twofold k s + twofold k t := by
  standardize; funext i; simp [Pi.single_apply]; split_ifs <;> ring

private theorem twofold_zero (k) : twofold k 0 = 0 := by
  simpa using twofold_sub k 0 0

include ok

private theorem spare_marker : wick (k+1) ∈ pool (k+1) := by
  rw [mem_pool,hval_wick]
  xrtrop +cash unfold [RetireOK]

private theorem wick_diff : wick k ≠ wick (k+1) :=
  fun e => wick_retire (show k < k+1 from by xrtrop +cash) (e.symm ▸ spare_marker ok)

theorem twofold_wick (s) : twofold k s (wick k) = s :=
  duolog_i (wick_diff ok) s

theorem twofold_score {s} (b : |s| ≤ 2) :
    ScoreOK k scoreBudget (twofold k s) :=
  (score_duolog (wick_diff ok) ok.wick_mem
    (pool_anti (by xrtrop +cash) (spare_marker ok)) (by trop)).mono (by trop)


theorem toggle_realizes {s} (b : |s| ≤ 1) :
    Realizes (toggle k s) (wide (dil (twofold k s))) := by
  unfold toggle; split
  · subst s; rw [twofold_zero,dil_zero,wide_one]
    exact .one
  exact strike_realizes (twofold_score ok (by trop))

theorem toggle_passage {s t} (b : |s| ≤ 1) (c : |t| ≤ 1) :
    Passage k (toggle k s) (toggle k t) (twofold k (t-s)) := by
  refine passage_dil (twofold_score ok (by trop)) ?_
  rw [twofold_sub,dil_add,dil_neg,wide_mul,wide_inv]
  exact (toggle_realizes ok b).inv.mul (toggle_realizes ok c)

theorem twofold_sum (f : Ramp.Profile) (s) :
    f.sum (twofold k s) = 2 * f.sq s := by
  rw [twofold,duolog,sub_eq_add_neg,f.sum_add,f.sum_neg,f.sum_single,f.sum_single,two_mul]
  have e := wick_diff ok
  standardize with e; intro i
  simp [Pi.single_apply]
  grind

end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
