/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Boot
public import OAI.NumberTheory.RankCircuits.Rectangle.SlotOrder
public import OAI.NumberTheory.RankCircuits.Rectangle.Guards

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Stamp

/-- Truncate to (at least one) orders. -/
def notch (s : Stamp) (n i : ℕ) : Stamp :=
  { s with
    t := min s.t (((max i 1 : ℕ) : ℝ) / (max n 1 : ℕ))
    t_pos := lt_min s.t_pos (by positivity) }

end Stamp

namespace Params
variable (z : Params)

/-- Truncate to i orders (minimum one). -/
@[internal] def notch (s : Slot) (i : ℕˢ) : Slot :=
  ★[n := z.n](s.notch n i)

variable (s : Slot) (i : ℕˢ)

@[simp] theorem notch_I : (z.notch s i).I = s.I := by standardize; rfl

theorem notch_le : z.notch s i ≤ s := by
  rw [Slot.le_def, notch_I, HB.subset]
  exact ⟨⟨le_rfl, le_rfl⟩, by standardize; apply min_le_left⟩

theorem notch_mono {i j : ℕˢ} (h : i ≤ j) : z.notch s i ≤ z.notch s j := by
  rw [Slot.le_def, notch_I, notch_I, HB.subset]
  refine ⟨⟨le_rfl,le_rfl⟩, ?_⟩
  standardize with h
  simp only [Stamp.notch]
  gcongr

theorem notch_t : (z.notch s i).t = min s.t ((max (i : ℝˢ) 1) / z.n) := by
  have h := z.n_pos
  standardize with h
  simp [Stamp.notch, max_eq_left (show 1 ≤ _ from h)]

theorem notch_m : (z.notch s i).m z.n = min (s.m z.n) (max i 1) := by
  have h := z.n_pos
  standardize with h
  simp only [Stamp.m, Stamp.notch, max_eq_left (show 1 ≤ _ from h)]
  rw [mul_min_of_nonneg _ _ (by positivity), mul_div_cancel₀ _ (by positivity),
    Monotone.map_min Nat.ceil_mono, Nat.ceil_natCast]

theorem notch_full {i : ℕˢ} (h : s.m z.n ≤ i) : z.notch s i = s := by
  apply Slot.ext (z.notch_I ..)
  rw [notch_t, min_eq_left]
  have n := z.n_pos
  standardize with h n
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact le_max_of_le_left (Nat.ceil_le.mp h)

theorem notch_zero_mu : z.G.res (z.notch s 0).mu = 0 := by
  unfold Slot.mu Slot.ell
  rw [notch_I, notch_t]
  rw [show ((0 : ℕˢ):ℝˢ) = 0 by standardize; simp]
  rtrop

end Params
end OAI.NumberTheory.RankCircuits.Square
