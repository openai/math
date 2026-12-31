module

public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# A version of the Ekeland variational principle

Ascending to an optimum up to a penalty ε times distance.
Only need an upper bound on improvements of the starting point.
-/

@[expose] public section

namespace OAI.Optimization.Langlands

open Filter Set

/-- Ekeland, for real-valued upper semicontinuous functions on complete spaces. -/
theorem ascent_max {X : Type*} [PseudoMetricSpace X] [CompleteSpace X]
    {f : X → ℝ} (hf : UpperSemicontinuous f) {ε : ℝ} (he : 0 < ε)
    (x : X) (hb : ∃ C, ∀ y, f x + ε * dist x y ≤ f y → f y ≤ C) :
    ∃ y, f x + ε * dist x y ≤ f y ∧
      ∀ z, f y + ε * dist y z ≤ f z → f z ≤ f y := by
  let r (a b : X) := f a + ε * dist a b ≤ f b
  have refl (a : X) : r a a := by simp [r]
  have trans {a b c : X} (hab : r a b) (hbc : r b c) : r a c := by
    unfold r at *
    linear_combination hab + hbc + ε * dist_triangle a b c
  have closed (a : X) : IsClosed {b | r a b} := by
    have con : Continuous (fun b => -(ε * dist a b)) :=
      ((continuous_const.dist continuous_id).const_mul _).neg
    convert (hf.add con.upperSemicontinuous).isClosed_preimage (f a) using 1
    ext b
    change _ ↔ f a ≤ f b + -(ε * dist a b)
    rw [← sub_eq_add_neg, le_sub_iff_add_le]
    rfl
  have step (n : ℕ) (a : X) : ∃ b, r x a →
      r a b ∧ ∀ c, r a c → f c < f b + 1 / (n+1 : ℝ) := by
    by_cases ha : r x a
    swap
    · exact ⟨x, fun h => False.elim (ha h)⟩
    let s := f '' {c | r a c}
    have ne : s.Nonempty := ⟨_, a, refl a, rfl⟩
    have bd : BddAbove s := by
      obtain ⟨C, h⟩ := hb
      use C
      rintro _ ⟨c, hc, rfl⟩
      exact h c (trans ha hc)
    obtain ⟨_, ⟨b, hb, rfl⟩, h⟩ :=
      exists_lt_of_lt_csSup ne
        (sub_lt_self _ (show 0 < 1 / (n+1 : ℝ) by positivity))
    exact ⟨b, fun _ => ⟨hb, fun c hc =>
      (le_csSup bd ⟨c, hc, rfl⟩).trans_lt (sub_lt_iff_lt_add.mp h)⟩⟩
  choose w hw using step
  let z : ℕ → X := Nat.rec x w
  have h (n) : r x (z n) := by
    induction n with
    | zero => exact refl x
    | succ n ih => exact trans ih (hw n _ ih).1
  have next (n) : r (z n) (z (n+1)) := (hw n _ (h n)).1
  have chain {n m} (hnm : n ≤ m) : r (z n) (z m) := by
    induction m, hnm using Nat.le_induction with
    | base => exact refl _
    | succ m _ ih => exact trans ih (next m)
  have tight (n c) (hc : r (z n) c) : f c < f (z (n+1)) + 1 / (n+1 : ℝ) :=
    (hw n _ (h n)).2 _ hc
  have cauchy : CauchySeq z := by
    apply Metric.cauchySeq_iff'.mpr
    intro d hd
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mul_pos he hd)
    refine ⟨n+1, fun m hm => ?_⟩
    rw [dist_comm]
    apply lt_of_mul_lt_mul_left _ he.le
    have r₁ := chain hm
    have r₂ := tight n _ (trans (next n) r₁)
    unfold r at r₁
    linear_combination r₁ + r₂ + hn
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete cauchy
  have limit (n) : r (z n) y :=
    (closed _).mem_of_tendsto hy ((eventually_ge_atTop n).mono fun _ h => chain h)
  refine ⟨y, limit 0, ?_⟩
  intro c hc
  by_contra! hh
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hh)
  have hc' := tight n c (trans (limit n) hc)
  have hl : f (z (n+1)) ≤ f y :=
    (le_add_of_nonneg_right (mul_nonneg he.le dist_nonneg)).trans (limit (n+1))
  linarith

/-- Convenient version. -/
theorem ekeland {X : Type*} [PseudoMetricSpace X] [CompleteSpace X]
    {f : X → ℝ} (hf : UpperSemicontinuous f) {ε : ℝ} (he : 0 < ε)
    (x : X) (hb : ∃ C, ∀ y, f x + ε * dist x y ≤ f y → f y ≤ C) :
    ∃ y, f x + ε * dist x y ≤ f y ∧
      ∀ z, f z ≤ f y + ε * dist y z := by
  obtain ⟨y, h, hy⟩ := ascent_max hf he x hb
  refine ⟨y, h, fun z => ?_⟩
  rcases le_total (f z) (f y + ε * dist y z) with h|h
  · exact h
  · exact (hy z h).trans (le_add_of_nonneg_right (by positivity))

end OAI.Optimization.Langlands
