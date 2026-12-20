module

public import OAI.NumberTheory.RankCircuits.Freeze.Ward
public import OAI.NumberTheory.RankCircuits.Archive.Field

/-!
Internal Ward API. See Freeze/Ward.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq
open EC Square


variable (E : Env)

@[internal] def Ward (n : ℕˢ) (t : ℝˢ) (x : (field E).K) : Prop :=
  ★[j := job E](j.Ward n t x)

@[internal] def purge (n : ℕˢ) : ℕˢ := ★(E.purge n)
@[internal] def apron (n : ℕˢ) : ℝˢ := ★(E.apron n)

@[scoped trop_trigger NSA.hnatCast]
theorem purge_pos (n) : 0 < (purge E n : ℝˢ) := by
  standardize; exact Nat.cast_pos.mpr (E.purge_pos _)

@[scoped trop_trigger apron]
theorem apron_eq (n) : 0 ≤ apron E n ∧ apron E n = (n:ℝˢ) * std (E.apron 1) := by
  standardize; exact ⟨E.apron_nonneg _, E.apron_eq _⟩

@[scoped trop_trigger hlog]
theorem purge_log (n) :
    0 ≤ hlog (purge E n) ∧ hlog (purge E n) ≤ apron E n := by
  standardize
  exact ⟨E.purge_log_nonneg _, le_add_of_nonneg_right (Nat.cast_nonneg _)⟩

variable {E} {n m : ℕˢ} {t s : ℝˢ} {x y : (field E).K}

theorem Ward.mono (h : Ward E n t x) (a : n ≤ m) (b : t ≤ s) :
    Ward E m s x := by standardize with h a b; exact h.mono a b

theorem Ward.ne (h : Ward E n t x) : x ≠ 0 := by standardize with h; exact h.ne

theorem Ward.mul (h : Ward E n t x) (g : Ward E m s y) :
    Ward E (n+m) (t+s) (x*y) := by standardize with h g; exact h.mul g

theorem Ward.whole (h : Ward E n t x) :
    NF.Whole ((field E).nn (purge E n) * x) := by standardize with h; exact h.whole

end OAI.NumberTheory.RankCircuits.Igneous
