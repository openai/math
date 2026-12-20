/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Pattern

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Bank

open scoped Classical
variable {a d n : ℕ}

/-- No jumps in subset sums over any prefix. -/
def Runs (w : ℕ → ℕ) := ∀ i, w i ≤ (∑ j ∈ Finset.range i, w j) + 1

lemma Runs.split {w : ℕ → ℕ} (runs : Runs w)
    (le : a ≤ ∑ i ∈ Finset.range n, w i) :
    ∃ r : Fin n → Prop, ∑ i, (if r i then w i.val else 0) = a := by
  induction n generalizing a with
  | zero =>
    simp at le
    exact ⟨fun _ => False, by simp [le]⟩
  | succ n ih =>
    by_cases h : a ≤ ∑ i ∈ Finset.range n, w i
    · obtain ⟨r,e⟩ := ih h
      exact ⟨Fin.lastCases False r, by simpa [Fin.sum_univ_castSucc] using e⟩
    rw [Finset.sum_range_succ] at le
    obtain ⟨r,e⟩ := ih (a:=a - w n) (by omega)
    have step := runs n
    exact ⟨Fin.lastCases True r, by
      rw [Fin.sum_univ_castSucc]
      simpa only [Fin.lastCases_castSucc,Fin.lastCases_last,
        Fin.val_castSucc,Fin.val_last,ite_true,e] using
        show a - w n + w n = a by omega⟩

def bit (B j : ℕ) := 2 ^ min j B

def limit (B D : ℕ) := ∑ j ∈ Finset.range D, bit B j

lemma bit_runs (B : ℕ) : Runs (bit B) := by
  intro j
  induction j with
  | zero => simp [bit]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have : bit B (j + 1) ≤ bit B j * 2 := by
      unfold bit
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega

lemma limit_high (B extra) : extra * 2 ^ B ≤ limit B (B+extra) := by
  induction extra with
  | zero => simp
  | succ i ih =>
    rw [limit,← add_assoc,Finset.sum_range_succ,
        show bit B (B+i) = 2 ^ B by simp [bit],add_mul,one_mul]
    exact add_le_add_left ih _

/-- For pitch compression, exhaust an exact number of copies. -/
def share (d j : ℕ) := min d (2 ^ (j+1) - 1) - min d (2 ^ j - 1)

lemma sum_share (d n) :
    ∑ j ∈ Finset.range n, share d j = min d (2 ^ n - 1) := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, share, pow_succ]
    omega

lemma share_runs (d) : Runs (share d) := by
  intro i
  rw [sum_share, share, pow_succ]
  omega

lemma split_share (hd : d < 2 ^ n) (le : a ≤ d) :
    ∃ r : Fin n → Prop, ∑ i, (if r i then share d i.val else 0) = a := by
  apply (share_runs d).split
  rw [sum_share]
  omega

end OAI.NumberTheory.RankCircuits.Spectral.Bank
