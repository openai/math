module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Exterior

/-!
# Uniformity of the individual charges
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

variable {n : ℕ} {E I : Type} [Fintype I]

namespace Stroke

variable (s : Stroke n E)

def wave (w : Weights n E I) (k : ℤ) : ℤ :=
  ∑ i, if k ≤ s.span w i then s.torque w i else 0

lemma wave_common {w : Weights n E I} (hw : Balanced w)
    (t : Stroke n E) (h : s.spin = t.spin) : s.wave w = t.wave w := by
  obtain ⟨τ, ht⟩ := hw t.wire s.wire (.refl _)
  funext k
  unfold wave
  rw [← Equiv.sum_comp τ]
  apply Finset.sum_congr rfl
  intro i _
  simp only [torque_eq, span, h, ht]
  rfl

lemma positive_moment {w : Weights n E I} (hw : Balanced w) :
    s.moment w = ∑ i, if 0 < s.torque w i then s.torque w i ^ 2 else 0 := by
  obtain ⟨τ, ht⟩ := s.paired hw
  set p := fun i => if 0 < s.torque w i then s.torque w i ^ 2 else 0
  set m := fun i => s.torque w i * s.span w i
  change ∑ i, m i = ∑ i, p i
  have hm (i) : m i + m (τ i) = s.torque w i ^ 2 := by
    unfold m
    rw [(ht _).1, neg_mul, ← sub_eq_add_neg, ← mul_sub, ← (ht _).2, pow_two]
  have eq : ∑ i, (m i + m (τ i)) = ∑ i, (p i + p (τ i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hm]
    unfold p
    rw [(ht _).1, neg_sq]
    rcases lt_trichotomy (s.torque w i) 0 with h|h|h
    · simp [h, not_lt.mpr h.le]
    · simp [h]
    · simp [h, not_lt.mpr h.le]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp, Equiv.sum_comp] at eq
  omega

lemma le_moment {w : Weights n E I} (hw : Balanced w)
    (r : I) (hr : 0 < s.torque w r) :
    s.torque w r ^ 2 ≤ s.moment w := by
  rw [positive_moment s hw]
  simpa [hr] using (Finset.single_le_sum (f := fun i =>
    if 0 < s.torque w i then s.torque w i ^ 2 else 0)
    (fun _ _ => by split <;> simp [sq_nonneg]) (Finset.mem_univ r))

end Stroke

namespace Recipe

variable [DecidableEq I] {w : Weights n E I} {s : Stroke n E}
  (a : Recipe w s)

def threshold (j : Fin a.b) : ℤ := j.val - a.c + 1

set_option backward.isDefEq.respectTransparency.types false in
lemma rate_wave (j : Fin a.b) :
    a.rate (some j) = s.wave w (a.threshold j) -
      if s.span w a.read = a.threshold j then s.torque w a.read else 0 := by
  rw [show ∀ x y z : ℤ, x = y - z ↔ y - x = z by omega]
  unfold Stroke.wave
  change _ - (∑ i, if (a.expansion (some j)).Moves i then s.torque w i else 0) = _
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a.read]
  · simp only [threshold, moves_some, mark, ite_eq_left]
    split_ifs <;> omega
  · intro i _ hi
    simp only [threshold, moves_some, mark, ite_eq_right hi]
    split_ifs <;> omega
  · simp

end Recipe

namespace Stroke

variable [Fintype E] [DecidableEq E] (s : Stroke n E)

/-- The wire weight vector of the Lie read. -/
lemma read_weight (k : Fin n) :
    lieWeights n E (lieRead s) s.wire k =
      s.spin * ((if k = s.shaft then n else 0 : ℤ) - 1) := by
  let w := metalWeight n E
  let h (i j : Fin n) : ℤ := if 0 ≤ s.span w ⟨s.wire, i, j⟩ then 1 else 0
  have net (j : Fin n) :
      h k j - h j k = s.spin *
        ((if k = s.shaft then 1 else 0) - if j = s.shaft then 1 else 0) := by
    simp only [h, w, span, metalWeight, paste, rootWeight, basisWeight, true_and, spin]
    by_cases hk : k = s.shaft <;> by_cases hj : j = s.shaft <;>
      cases s.step.down <;> simp [hk, hj]
  change (∑ b ∈ s.fringe w, w b s.wire k) = _
  rw [fringe, Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single s.wire]
  · rw [Fintype.sum_prod_type]
    have eq (i j : Fin n) :
        (if 0 ≤ s.span w ⟨s.wire, i, j⟩ then w ⟨s.wire, i, j⟩ s.wire k else 0) =
        (if i = k then h i j else 0) - (if j = k then h i j else 0) := by
      simp only [h, w, metalWeight, paste, rootWeight, basisWeight, true_and]
      split_ifs <;> norm_num
    simp_rw [eq, Finset.sum_sub_distrib]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, net]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    by_cases hk : k = s.shaft <;> simp [hk]
  · intro b _ hb
    simp [w, metalWeight, paste, rootWeight, basisWeight, hb]
  · simp

lemma span_lieRead : s.span (lieWeights n E) (lieRead s) = n - 1 := by
  rw [span, read_weight]
  unfold spin
  split <;> simp

lemma torque_lieRead : s.torque (lieWeights n E) (lieRead s) = n := by
  rw [torque_eq, span_lieRead, read_weight, ite_eq_right s.shaft_ne_second.symm]
  unfold spin
  split <;> simp

lemma lie_moment : (n : ℤ) ^ 2 ≤ s.moment (lieWeights n E) := by
  rw [← torque_lieRead s]
  exact s.le_moment (balanced_lie _ _) _ (by rw [torque_lieRead]; have := s.hn; omega)

end Stroke

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
