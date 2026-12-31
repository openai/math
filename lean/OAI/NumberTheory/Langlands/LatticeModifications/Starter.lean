module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rows

/-!
# Stock and translated helpers

Allocating starters with a helper tree as in Paper 4,
`force:cut-class`. This version works directly
with a finite grid of recuts, and physical (rational) rates.

A finite type indexes helper groups; each unit of starter rate
requires `fee i` units of helper rate at `j+delay i`.
Assume the sum of `fee i * exp(-delay i/2)` is <1 (allow for
a rounding factor). This is the geometric-series bound in the
paper; here we just use the inequality.

Go through a finite set of desired starter recuts in increasing
order, always using exactly the remaining rate at that recut.
The hypothesis ensures positive remaining rate everywhere.
Thus the stock consumed is at least the stock at our chosen recuts,
giving the desired lower bound on total starting width without needing
an explicit inversion formula.
-/

@[expose] public section

noncomputable section

open Real

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Finset

variable {ι : Type*} [Fintype ι]

/-- Helper requirements on one starter at a worker row. -/
structure Helpers (ι : Type*) where
  delay : ι → ℝ
  delay_pos : ∀ i, 0 < delay i
  fee : ι → ℚ
  fee_nonneg : ∀ i, 0 ≤ fee i

namespace Helpers

variable (H : Helpers ι)

/-- Rate consumption at a recut. -/
def cost (start : ℝ → ℚ) (j : ℝ) : ℚ :=
  start j + ∑ i, H.fee i * start (j - H.delay i)

/-- Ratio of total width consumed (helpers + starter) to starting width. -/
def multiplier : ℝ :=
  1 + ∑ i, H.fee i * exp (-H.delay i)

/-- Demand ratio. -/
def demand : ℝ :=
  ∑ i, H.fee i * exp (-H.delay i / 2)

lemma multiplier_pos : 0 < H.multiplier :=
  add_pos_of_pos_of_nonneg one_pos <| sum_nonneg fun i _ =>
    mul_nonneg (Rat.cast_nonneg.mpr (H.fee_nonneg i)) (exp_pos _).le

lemma cost_nonneg {start : ℝ → ℚ} (hs : ∀ j, 0 ≤ start j) (j : ℝ) :
    0 ≤ H.cost start j :=
  add_nonneg (hs _) (sum_nonneg fun _ _ => mul_nonneg (H.fee_nonneg _) (hs _))

private lemma greedy (S : Finset ℝ) (r : ℝ → ℚ) (hr : ∀ j, 0 ≤ r j)
    (hc : ∀ j, ∑ i, H.fee i * r (j - H.delay i) ≤ r j) :
    ∃ s : ℝ → ℚ, (∀ j, 0 ≤ s j) ∧ (∀ j, s j ≤ r j) ∧ (∀ j ∉ S, s j = 0) ∧
      ∀ j ∈ S, H.cost s j = r j := by
  induction S using induction_on_max with
  | empty => exact ⟨0, fun _ => le_rfl, hr, by simp, by simp⟩
  | insert a S h ih =>
    obtain ⟨s,h0,h1,h2,hg⟩ := ih
    let b := ∑ i, H.fee i * s (a - H.delay i)
    let t := Function.update s a (r a - b)
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · intro j
      obtain rfl | hn := eq_or_ne a j
      · rw [show t a = _ from Function.update_self ..]
        exact sub_nonneg.mpr (le_trans (sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (h1 _) (H.fee_nonneg i)) (hc _))
      · simpa [t, Ne.symm hn] using h0 j
    · intro j
      obtain rfl | hn := eq_or_ne a j
      · rw [show t a = _ from Function.update_self ..]
        exact sub_le_self _ <| sum_nonneg fun i _ => mul_nonneg (H.fee_nonneg i) (h0 _)
      · simpa [t, Ne.symm hn] using h1 j
    · intro j hj
      rw [mem_insert, not_or] at hj
      exact (Function.update_of_ne hj.1 ..).trans (h2 _ hj.2)
    · intro j hj
      have hja : j ≤ a := (mem_insert.mp hj).elim le_of_eq (fun hj => (h j hj).le)
      have e : ∑ i, H.fee i * t (j - H.delay i) = ∑ i, H.fee i * s (j - H.delay i) :=
        sum_congr rfl fun i _ => congrArg _ <| Function.update_of_ne
          ((sub_lt_self j (H.delay_pos i)).trans_le hja).ne ..
      rw [cost, e]
      rcases mem_insert.mp hj with rfl | hj
      · simp [t, b]
      · rw [show t j = s j from Function.update_of_ne (h j hj).ne ..]
        exact hg j hj

end Helpers

namespace Micro

variable (m : Micro)

/-- Width corresponding to a given worker rate at a recut. -/
def portion (j : ℝ) (r : ℚ) : ℝ :=
  m.M ^ 2 * r * m.workerAmp * exp (-j)

lemma portion_nonneg (j : ℝ) {r : ℚ} (h : 0 ≤ r) :
    0 ≤ m.portion j r := by unfold portion; positivity

lemma portion_zero (j : ℝ) :
    m.portion j 0 = 0 := by simp [portion]

end Micro

namespace Helpers

variable (H : Helpers ι) (m : Micro)

/-- Starter set with all translates in stock. -/
structure Available (S : Finset ℝ) : Prop where
  sub : S ⊆ m.recuts
  delay_mem : ∀ j ∈ S, ∀ i, j + H.delay i ∈ m.recuts

lemma portion_cost (s : ℝ → ℚ) (j : ℝ) :
    m.portion j (H.cost s j) =
      m.portion j (s j) + ∑ i, H.fee i * exp (-H.delay i) *
        m.portion (j - H.delay i) (s (j - H.delay i)) := by
  unfold Micro.portion cost
  push_cast
  rw [mul_add, add_mul, add_mul, mul_sum, sum_mul, sum_mul]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [show exp (-j) = exp (-H.delay i)*exp (-(j-H.delay i)) by
    rw [← exp_add]; congr 1; ring]
  ring

lemma total_cost {S : Finset ℝ} (ha : H.Available m S) {s : ℝ → ℚ}
    (h : ∀ j ∉ S, s j = 0) :
    ∑ j ∈ m.recuts, m.portion j (H.cost s j) =
      H.multiplier * ∑ j ∈ S, m.portion j (s j) := by
  simp_rw [portion_cost]
  rw [sum_add_distrib, sum_comm (s := m.recuts), multiplier, add_mul, one_mul, sum_mul]
  congr 1
  · exact (sum_subset ha.sub (by intros; rw [h, m.portion_zero]; assumption)).symm
  · refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum]
    congr 1
    have hs : S.image (· + H.delay i) ⊆ m.recuts :=
      image_subset_iff.mpr fun j hj => ha.delay_mem j hj i
    rw [← sum_subset hs]
    · rw [sum_image (by intros a _ b _ hab; exact add_right_cancel hab)]
      simp
    · intro j _ hj
      rw [h, m.portion_zero]
      exact fun h' => hj (mem_image.mpr ⟨_, h', sub_add_cancel ..⟩)

end Helpers

namespace ClockData

variable {Leg : Type} [Fintype Leg]
variable (c : ClockData Leg) (x : Chip) (m : Micro) (w : m.Worker)

lemma width_le_portion (j : ℝ) :
    c.variantWidth x m w * m.prob j ≤
      m.portion j (c.workerRate x m w j) := by
  rw [← workerW_width]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (m.le_wt (c.workerW_pos ..)) (by positivity)) (by positivity)

lemma portion_le (j : ℝ) :
    m.portion j (c.workerRate x m w j) ≤
      c.variantWidth x m w * m.prob j * (1 + exp (-m.M)) := by
  rw [← workerW_width, mul_right_comm _ (exp (-j)), mul_right_comm _ m.workerAmp]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (m.wt_le (c.workerW_pos ..)) (by positivity)) (by positivity)

lemma workerW_sub (j d : ℝ) :
    c.workerW x m w (j - d) = c.workerW x m w j * exp (-d/2) := by
  unfold workerW
  rw [sub_eq_add_neg, Micro.prob_add, exp_add,
    show exp (-d/2) = exp (- -d/2) * exp (-d) by rw [← exp_add]; congr 1; ring]
  ring

lemma workerRate_sub_le (j d : ℝ) :
    (c.workerRate x m w (j - d) : ℝ) ≤
      c.workerRate x m w j * exp (-d/2) * (1 + exp (-m.M)) := by
  apply le_of_mul_le_mul_left _ (show 0 < m.M ^ 2 by positivity)
  rw [← mul_assoc, ← mul_assoc]
  apply le_trans (m.wt_le (c.workerW_pos ..))
  rw [workerW_sub]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (m.le_wt (c.workerW_pos ..)) (by positivity)) (by positivity)

variable (H : Helpers ι)

/-- A starter allocation for this stock of worker rows. -/
structure Starter (S : Finset ℝ) where
  /-- Starting rate at each recut. -/
  start : ℝ → ℚ
  nonneg (j : ℝ) : 0 ≤ start j
  zero : ∀ j ∉ S, start j = 0
  cost_le (j : ℝ) : H.cost start j ≤ c.workerRate x m w j
  cost_eq : ∀ j ∈ S, H.cost start j = c.workerRate x m w j
  lower : ∀ j ∈ S,
    (c.workerRate x m w j : ℝ) * (1 - H.demand * (1 + exp (-m.M))) ≤ start j
  total :
    c.variantWidth x m w * ∑ j ∈ S, m.prob j ≤
      H.multiplier * ∑ j ∈ S, m.portion j (start j)

/-- Allocate starters with translated helpers, at the physical rates. -/
theorem starter_nonempty {S : Finset ℝ} (ha : H.Available m S)
    (hd : H.demand * (1 + exp (-m.M)) ≤ 1) :
    Nonempty (c.Starter x m w H S) := by
  let r := c.workerRate x m w
  have hr (j) : 0 ≤ r j := (c.workerRate_pos ..).le
  have hcr (j) :
      ((∑ i, H.fee i * r (j-H.delay i) : ℚ):ℝ) ≤
        (r j : ℝ) * (H.demand * (1 + exp (-m.M))) := by
    push_cast
    rw [Helpers.demand, sum_mul, mul_sum]
    refine sum_le_sum fun i _ => le_trans (mul_le_mul_of_nonneg_left
      (c.workerRate_sub_le x m w j _) (Rat.cast_nonneg.mpr (H.fee_nonneg i))) ?_
    dsimp [r]
    exact le_of_eq (by ring)
  have hc (j) : ∑ i, H.fee i * r (j-H.delay i) ≤ r j :=
    Rat.cast_le (K := ℝ) |>.mp ((hcr j).trans
      (mul_le_of_le_one_right (Rat.cast_nonneg.mpr (hr _)) hd))
  obtain ⟨s,h0,h1,h2,h3⟩ := H.greedy S r hr hc
  have hcs (j) : ∑ i, H.fee i * s (j-H.delay i) ≤
      ∑ i, H.fee i * r (j-H.delay i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 _) (H.fee_nonneg i)
  refine ⟨⟨s,h0,h2,?_,h3,?_,?_⟩⟩
  · intro j
    by_cases hj : j ∈ S
    · exact (h3 j hj).le
    · rw [Helpers.cost, h2 j hj, zero_add]
      exact (hcs j).trans (hc j)
  · intro j hj
    rw [mul_sub, mul_one, sub_le_iff_le_add]
    change (r j : ℝ) ≤ _
    nth_rw 1 [← h3 j hj]
    rw [Helpers.cost, Rat.cast_add]
    exact add_le_add le_rfl ((Rat.cast_le.mpr (hcs j)).trans (hcr j))
  · rw [← H.total_cost m ha h2, mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg ha.sub fun j _ _ =>
      m.portion_nonneg j (H.cost_nonneg h0 _))
    refine sum_le_sum fun j hj => ?_
    rw [h3 j hj]
    exact c.width_le_portion ..

end ClockData

end OAI.NumberTheory.Langlands.LatticeModifications
