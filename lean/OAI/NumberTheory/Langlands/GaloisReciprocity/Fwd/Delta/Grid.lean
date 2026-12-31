module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Gain
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Sampling a gain filtration on a grid

Use right Riemann sums on `[0,1]`. The average overlap with a test
cut bounds its gain up to one mesh step. Conversely the gain bounds
the average rank of the restricted optimizer.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta

/-- Right Riemann sum. -/
def gridMean (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f ((↑(i + 1) : ℝ) / n)

namespace gridMean

variable {n : ℕ}

theorem mono {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) : gridMean n f ≤ gridMean n g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => h _) (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem add (n : ℕ) (f g : ℝ → ℝ) :
    gridMean n (fun x => f x + g x) = gridMean n f + gridMean n g := by
  rw [gridMean, Finset.sum_add_distrib, mul_add]; rfl

theorem mul (n : ℕ) (b : ℝ) (f : ℝ → ℝ) :
    gridMean n (fun x => b * f x) = b * gridMean n f := by
  rw [gridMean, ← Finset.mul_sum, mul_left_comm]; rfl


theorem sum (n : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) :
    gridMean n (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, gridMean n (f i) := by
  rw [gridMean, Finset.sum_comm, Finset.mul_sum]
  rfl

theorem zero : gridMean n (fun _ => 0) = 0 := by rw [gridMean, Finset.sum_const_zero, mul_zero]

/-- Telescoping estimate via a potential. -/
theorem telescope (hn : 0 < n) (f g p : ℝ → ℝ)
    (h : ∀ x y : ℝ, 0 ≤ x → y = x + (n : ℝ)⁻¹ →
      (n : ℝ)⁻¹ * f y + p y ≤ (n : ℝ)⁻¹ * g y + p x) :
    gridMean n f + p 1 ≤ gridMean n g + p 0 := by
  let t (k : ℕ) : ℝ := (k : ℝ) / n
  have h₀ (k : ℕ) :
      (n : ℝ)⁻¹ * (∑ i ∈ Finset.range k, f (t (i + 1))) + p (t k) ≤
      (n : ℝ)⁻¹ * (∑ i ∈ Finset.range k, g (t (i + 1))) + p (t 0) := by
    induction k with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, le_rfl]
    | succ k ih =>
      have hk : 0 ≤ t k := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hk' : t (k + 1) = t k + (n : ℝ)⁻¹ := by
        unfold t; rw [Nat.cast_add, Nat.cast_one, add_div, one_div]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linear_combination ih + h _ _ hk hk'
  have ht : t n = 1 := div_self (Nat.cast_pos (α := ℝ) |>.mpr hn).ne'
  have ht' : t 0 = 0 := by unfold t; rw [Nat.cast_zero, zero_div]
  exact (ht' ▸ ht ▸ h₀ n)

end gridMean

namespace Gain

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {f : L → ℝ} (hf : Gain f)
include hf

theorem opt_zero (x : L) : opt f ⊥ x 0 = x := by
  have hx := (hf.opt_mem (bot_le (a := x)) 0).2
  refine le_antisymm hx (hf.le_opt ⟨bot_le, le_rfl⟩ ?_)
  simpa only [net, zero_mul, sub_zero] using hf.mono hx

theorem net_opt_nonneg (x : L) (t : ℝ) : 0 ≤ net f t (opt f ⊥ x t) := by
  have h : (⊥ : L) ∈ Set.Icc ⊥ x := ⟨le_rfl, bot_le⟩
  simpa only [net, hf.bot, rk_bot, mul_zero, sub_zero] using hf.net_le_opt h t

theorem grid_le (x : L) {n : ℕ} (hn : 0 < n) :
    gridMean n (fun t => rk (opt f ⊥ x t)) ≤ f x := by
  let O := opt f ⊥ x
  have h : ∀ u v, net f u (O v) ≤ net f u (O u) :=
    fun _ v => hf.net_le_opt (hf.opt_mem (bot_le (a := x)) v) _
  let p := fun t => net f t (O t)
  have p0 : p 0 = f x := by dsimp only [p, O]; rw [hf.opt_zero, net, zero_mul, sub_zero]
  have p1 : 0 ≤ p 1 := hf.net_opt_nonneg x 1
  suffices gridMean n (fun t => rk (O t)) + p 1 ≤ gridMean n (fun _ => 0) + p 0 by
    rw [gridMean.zero, zero_add, p0] at this
    exact (le_add_of_nonneg_right p1).trans this
  refine gridMean.telescope hn _ _ _ ?_
  intro u v _ he
  specialize h u v
  dsimp only [p, net] at h ⊢
  linear_combination h - rk (O v) * he

theorem le_grid (hr : ∀ y, f y ≤ rk y) (x : L) {n : ℕ} (hn : 0 < n) :
    f x ≤ gridMean n (fun t => rk (x ⊓ opt f ⊥ ⊤ t)) + (n : ℝ)⁻¹ * rk x := by
  let O := opt f ⊥ x
  suffices f x ≤ gridMean n (fun t => rk (O t)) + (n : ℝ)⁻¹ * rk x by
    refine this.trans (add_le_add (gridMean.mono fun t => rk_mono (le_inf ?_ ?_)) le_rfl)
    · exact (hf.opt_mem bot_le t).2
    · exact hf.opt_mono bot_le bot_le le_rfl le_top le_rfl
  let p (t : ℝ) := (n : ℝ)⁻¹ * rk (O t) - net f t (O t)
  have p0 : p 0 = (n : ℝ)⁻¹ * rk x - f x := by
    dsimp only [p, O]; rw [hf.opt_zero, net, zero_mul, sub_zero]
  have p1 : 0 ≤ p 1 :=
    sub_nonneg.mpr (le_trans
      (show net f 1 (O 1) ≤ 0 by rw [net, one_mul]; exact sub_nonpos.mpr (hr _))
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (rk_nonneg _)))
  suffices gridMean n (fun _ => 0) + p 1 ≤ gridMean n (fun t => rk (O t)) + p 0 by
    rw [gridMean.zero, zero_add, p0] at this
    linear_combination this + p1
  refine gridMean.telescope hn _ _ _ ?_
  intro u v _ he
  have h : net f v (O u) ≤ net f v (O v) :=
    hf.net_le_opt (hf.opt_mem (bot_le (a := x)) u) _
  dsimp only [p, net] at h ⊢
  linear_combination h + rk (O u) * he

/-- In case of an additive decomposition. -/
theorem grid_inf_le {x y : L} (hd : Disjoint x y) (hs : Split f x y) (ht : x ⊔ y = ⊤)
    {n : ℕ} (hn : 0 < n) :
    gridMean n (fun t => rk (x ⊓ opt f ⊥ ⊤ t)) ≤ f x := by
  refine le_trans (gridMean.mono ?_) (hf.grid_le x hn)
  intro t
  have h := hf.opt_sup_inf hd hs bot_le bot_le t
  rw [ht, bot_sup_eq, inf_comm] at h
  exact le_of_eq (congrArg rk h)

end Gain
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta
