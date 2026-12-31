module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Leading
public import OAI.NumberTheory.Langlands.RankedBasic
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Adapters to use incidence on ranked lattices and with length

Also some gap calculus useful here.
-/

public section

namespace OAI.NumberTheory.Langlands

open WeightMonodromy.Incidence

theorem Length.isRank {C : Ac} [Abel C] (ℓ : Length C ℝ) {X : C} :
    IsRank (ℓ.sb (X := X)) :=
  ⟨ℓ.sb_mono, ℓ.modular, ℓ.sb_bot _⟩

namespace WeightMonodromy.Incidence

variable {L : Type*} [Lattice L] [Ranked L]
variable {ι : Type*}

theorem gain_rk (x y : L) : gain rk x y = gap x y := rfl

theorem gain_gap_bot [OrderBot L] (x y : L) :
    gain (gap · ⊥) x y = gap x y := by
  simp only [gain, gap, inf_bot_eq, sub_sub_sub_cancel_right]

section bounded

variable [BoundedOrder L]

theorem isRank_rk (h : rk (⊥ : L) = 0) : IsRank (rk (α := L)) :=
  ⟨rk_mono, rk_sup_add_rk_inf, h⟩

theorem isRank_gap_bot : IsRank (fun x : L => gap x ⊥) where
  mono _ _ h := gap_mono_left h _
  modular x y := by
    simp only [gap, inf_bot_eq]
    rw [sub_add_sub_comm, rk_sup_add_rk_inf, sub_add_sub_comm]
  bot := gap_self _

theorem Balanced.exists_noise [Fintype ι] {V : ι → L} {m : ι → ℝ} {ε : ℝ}
    (h : Balanced (gap · ⊥) V m ε) :
    ∃ n, gap n ⊥ ≤ 6 * ε ∧ ∑ i, gap (V i) n ≤ gap ⊤ (⊥ : L) := by
  obtain ⟨n, hn, hc⟩ := h.exists_clears isRank_gap_bot
  refine ⟨n, hn, ?_⟩
  simp_rw [← gain_gap_bot (y := n)]
  exact (hc Finset.univ).trans (gap_mono_left le_top _)

end bounded

/-! ## More gap calculus -/

theorem gap_of_ge {x y : L} (h : y ≤ x) : gap x y = rk x - rk y := by
  rw [gap, inf_eq_right.mpr h]

theorem gap_add (x y z : L) :
    gap (x ⊔ y) z = gap x (y ⊔ z) + gap y z := by
  simp only [gap_eq, sup_assoc, sub_add_sub_cancel]

theorem gap_sup_right_of_le {y z : L} (x : L) (h : y ≤ z) :
    gap (x ⊔ y) z = gap x z := by
  simp only [gap_eq, sup_assoc, sup_eq_right.mpr h]

theorem gap_sup_sup_le (x x' y y' : L) :
    gap (x ⊔ x') (y ⊔ y') ≤ gap x y + gap x' y' :=
  (le_add_of_nonneg_right (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)

theorem gap_sup_le (x y z : L) :
    gap (x ⊔ y) z ≤ gap x z + gap y z := by
  simpa only [sup_idem] using gap_sup_sup_le x y z z

/-- Lower bound on leading contribution from a conditional rank. -/
theorem gap_sub_le (x y z : L) :
    gap x z - gap y z ≤ gap x (y ⊔ z) := by
  rw [sub_le_iff_le_add, ← gap_add]
  exact gap_mono_left le_sup_left _

variable [OrderBot L]

theorem gap_finset_sup_sup_le (s : Finset ι) (X Y : ι → L) :
    gap (s.sup X) (s.sup Y) ≤ ∑ i ∈ s, gap (X i) (Y i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sup_empty, gap_self, Finset.sum_empty, le_rfl]
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hi]
    exact (gap_sup_sup_le ..).trans (add_le_add le_rfl ih)

theorem gap_finset_sup_le (s : Finset ι) (X : ι → L) (z : L) :
    gap (s.sup X) z ≤ ∑ i ∈ s, gap (X i) z :=
  (gap_anti_right (Finset.sup_le fun _ _ => le_rfl) _).trans
    (gap_finset_sup_sup_le s X (fun _ => z))

end WeightMonodromy.Incidence
end OAI.NumberTheory.Langlands
