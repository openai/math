module
import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Find

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

/-- Concrete sparse cutoff, before taking max with the outer index.
The formula is used via `ScaleSeq.horizonN_formula`. Keep real imports
private here. -/
@[no_expose] def horizonCount (n : ℕ) : ℕ :=
  let d : ℕ := 2 ^ (2 ^ (n ^ (510000000 + 1)))
  ⌈Real.exp (Real.exp ((57/100000) * Real.log d))⌉₊

theorem horizonCount_pos (n : ℕ) : 0 < horizonCount n :=
  Nat.ceil_pos.mpr (Real.exp_pos _)

namespace ShelfModel

def rootCount (n : ℕ) :=
  Nat.findGreatest (fun d => d ^ (n+1) ≤ max n (horizonCount n)) (max n (horizonCount n))

theorem le_rootCount {n d : ℕ} (h : d ^ (n+1) ≤ max n (horizonCount n)) :
    d ≤ rootCount n := by
  have : d ≤ d ^ (n+1) := Nat.le_self_pow (by omega) _
  exact Nat.le_findGreatest (this.trans h) h

theorem rootCount_pos (n : ℕ) : 0 < rootCount n := le_rootCount (d := 1) (by
  rw [one_pow]
  exact le_trans (horizonCount_pos _) (le_max_right ..))

theorem root_pow (n : ℕ) : rootCount n ^ (n+1) ≤ max n (horizonCount n) :=
  Nat.findGreatest_spec (P := fun d => d^(n+1) ≤ max n (horizonCount n)) (Nat.zero_le _) (by simp)

end ShelfModel
end OAI.NumberTheory.RankCircuits.NSA
