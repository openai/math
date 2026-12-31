module

public import OAI.NumberTheory.Langlands.LatticeModifications.Perturb

/-! # Completeness on changing index set -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CompleteDepth

variable {R : Type} [CommRing R] {I : ℝ → Ideal R}

lemma of_real (anti : Antitone I)
    (sep : ∀ x : R, (∀ s, x ∈ I s) → x = 0)
    (complete : ∀ x : ℝ → R, (∀ s t, s ≤ t → x t - x s ∈ I s) →
      ∃ y, ∀ s, y - x s ∈ I s) : CompleteDepth I where
  anti := anti
  sep x h := sep x fun s =>
    anti (le_max_left s 1) (h _ (lt_of_lt_of_le zero_lt_one (le_max_right ..)))
  complete d mono _ top x hx := by
    have trans {s : ℝ} {a b c : R} (h : a-b ∈ I s) (h' : b-c ∈ I s) :
        a-c ∈ I s := by simpa only [sub_add_sub_cancel] using add_mem h h'
    have hsub {s : ℝ} {m n : ℕ} (hm : s ≤ d m) (hn : s ≤ d n) :
        x n - x m ∈ I s := by
      have aux {i j : ℕ} (hi : s ≤ d i) (le : i ≤ j) :
          x j - x i ∈ I s := by
        induction j, le using Nat.le_induction with
        | base => rw [sub_self]; exact Ideal.zero_mem _
        | succ j le ih =>
          exact trans (anti (hi.trans (mono le)) (hx j)) ih
      rcases le_total m n with h | h
      · exact aux hm h
      · simpa only [neg_sub] using neg_mem (aux hn h)
    choose f hf using top
    obtain ⟨y, hy⟩ := complete (x ∘ f)
      (fun _ _ he => hsub (hf _) (he.trans (hf _)))
    exact ⟨y, fun m => trans (hy (d m)) (hsub le_rfl (hf _))⟩

lemma scale (h : CompleteDepth I) {c : ℝ} (hc : 0 < c) :
    CompleteDepth (fun s => I (s / c)) where
  anti _ _ le := h.anti (div_le_div_of_nonneg_right le hc.le)
  sep x hx := h.sep x fun s hs => by
    simpa only [mul_div_cancel_right₀ _ hc.ne'] using hx (s*c) (mul_pos hs hc)
  complete d mono pos top := h.complete (fun m => d m / c)
    (fun _ _ le => div_le_div_of_nonneg_right (mono le) hc.le)
    (div_pos pos hc)
    (fun b => (top (b*c)).imp fun _ h => (le_div_iff₀ hc).mpr h)

end OAI.NumberTheory.Langlands.LatticeModifications.CompleteDepth
