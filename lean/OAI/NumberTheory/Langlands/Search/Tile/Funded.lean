module

public import OAI.NumberTheory.Langlands.Search.Tile.Price
public import OAI.NumberTheory.Langlands.Search.Tile.PathTarget
import OAI.NumberTheory.Langlands.Search.Tile.Kits.Gain
import OAI.NumberTheory.Langlands.Search.Tile.Investment

/-!
# Funding criterion

Greedy markers limit the budget drift through each axis.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open scoped BigOperators

def drift (k n : ℕ) : ℝ := 4/k + 3/B n

namespace Kits
variable {g n k : ℕ} {L : Type} [CompleteLattice L] [Ranked L]
variable (K : Kits g n k) (w : World g n L) (J : Meter L)
  (c : Paints g n k) (a : Ax g)

structure Funded (j : ℕ) : Prop where
  zoom : (K a).zoom = zoomAt n a w.c j
  ok : (K a).OK w.c
  flush : (K a).Flush
  plan : ∃ R : Orders g n k, R.Runs (K a) ∧ K.Greedy w J c a R (K a).zoom

variable {K w J c a}

lemma Funded.congr {j} {K' : Kits g n k} (h : K.Funded w J c a j)
    (he : Agree (a.val+1) K K') : K'.Funded w J c a j := by
  obtain ⟨R,hr,hg⟩ := h.plan
  have e := he a (Nat.lt_succ_self _)
  constructor <;> rw [← e]
  · exact h.zoom
  · exact h.ok
  · exact h.flush
  · exact ⟨R,hr,hg.congr (he.mono (Nat.le_succ _))⟩

variable [CutOK L] [NeZero k] [Nonempty (Bin n)]

lemma Funded.step {j} (h : K.Funded w J c a j) (hk : K.OK w) (hc : c.OK) :
    K.balance w J c (a.val+1) ≤ K.balance w J c a + drift k n := by
  obtain ⟨R,hr,hg⟩ := h.plan
  have one (i : Fin k) :
      fuel (K.winning w J c a i) ≤
        K.score w J c a R i.succ (R i.succ) + 1/k + 3/B n := by
    obtain ⟨v,hv,e⟩ := hk.win_bid J hc hr i
    exact e.trans (add_le_add (hg _ v hv) le_rfl)
  rw [balance_succ]
  refine (avg_mono one).trans ?_
  simp only [Finset.expect_add_distrib, Fintype.expect_const, drift]
  linear_combination hk.paid_avg J hc h.flush hr

lemma balance_bound (hk : K.OK w) (hc : c.OK)
    {j : Ax g → ℕ} (h : ∀ a, K.Funded w J c a (j a))
    (s : Win g n) {m : ℕ} (hm : m ≤ g+1) :
    K.balance w J c m ≤ mean g n / 2 * J.total + m * drift k n := by
  induction m with
  | zero => simpa using K.balance_zero w J c s
  | succ m ih =>
    exact ((h ⟨m,hm⟩).step hk hc).trans
      ((add_le_add (ih (Nat.le_of_succ_le hm)) le_rfl).trans_eq
        (by rw [Nat.cast_succ, add_mul, one_mul, add_assoc]))

end Kits
end OAI.NumberTheory.Langlands.Search.Tile
