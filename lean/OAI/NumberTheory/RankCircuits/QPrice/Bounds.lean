module

public import OAI.NumberTheory.RankCircuits.QPrice.Diagonal

/-!
# Kernel bounds
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

variable {X Y : Type} [Fintype X] [Fintype Y]
  {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
  {f : X × Y → K}

lemma column_entry {g : Y → K} {c : ℝ} (h : ColumnBound v na c g) (y) :
    v (g y) ≤ c := by
  cases na
  · exact (Finset.single_le_sum (f := fun y => v (g y))
      (fun _ _ => v.nonneg _) (Finset.mem_univ y)).trans (ColumnBound.false_iff.mp h)
  · exact ColumnBound.true_iff.mp h y

lemma bounded_kernel (c : K) (hf : (L.prod M).Pure f)
    (hi : ∀ x, ColumnBound v na (v c) (fun y => f (x,y)))
    (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    p.val M U ≤ scaleBot k (logBot (v c)) + p.val L T := by
  by_cases hc : c = 0
  · have h0 x y : f (x,y) = 0 := by
      have := column_entry (hi x) y
      rw [hc, map_zero] at this
      exact v.eq_zero.mp (le_antisymm this (v.nonneg _))
    rw [show U = 0 from funext fun y => by simp [h, h0], p.val_zero]
    exact bot_le
  rw [← p.val_smul]
  refine p.mono_kernel (((L.prod M).pure_const c⁻¹).mul hf) ?_ ?_
  · intro x
    cases na
    · rw [ColumnBound.false_iff]
      simp only [map_mul, map_inv₀, ← Finset.mul_sum]
      rw [inv_mul_le_iff₀ (v.pos hc), mul_one]
      exact ColumnBound.false_iff.mp (hi x)
    · rw [ColumnBound.true_iff]
      intro y
      rw [map_mul, map_inv₀, inv_mul_le_iff₀ (v.pos hc), mul_one]
      exact ColumnBound.true_iff.mp (hi x) y
  · intro y
    rw [h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm, mul_inv_cancel₀ hc, one_mul]

lemma na_kernel (p : QPrice S v true k) {b : WithBot ℝ} (hf : (L.prod M).Pure f)
    (hi : ∀ i, scaleBot k (logBot (v (f i))) ≤ b)
    (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    p.val M U ≤ b + p.val L T := by
  rcases isEmpty_or_nonempty (X × Y) with hem | hn
  · rw [show U = 0 from funext fun y => by
      rw [h, Finset.sum_eq_zero (fun x _ => isEmptyElim (x,y))]
      rfl, p.val_zero]
    exact bot_le
  · obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => v (f i))
      Finset.univ_nonempty
    exact (p.bounded_kernel (f i) hf (fun x => ColumnBound.true_iff.mpr
      (fun y => hmax (x,y) (Finset.mem_univ _))) h).trans (add_le_add (hi i) le_rfl)

private lemma pair_value (a : S) :
    p.val (Layout.atom a Bool) (fun _ => 1) = ↑(p.width {a} * Real.log 2) := by
  rw [p.val_atom, soft_const]
  simp

private lemma singleton_upper (a : S) (c : K)
    (h : ColumnBound v na (v c) (fun _ : Bool => (1:K))) :
    ↑(p.width {a} * Real.log 2) ≤ scaleBot k (logBot (v c)) := by
  let L := Layout.subsingle S Unit
  rw [← pair_value, ← add_zero (scaleBot ..), ← p.val_one L]
  exact p.bounded_kernel c ((L.prod (Layout.atom a Bool)).pure_const 1)
    (fun _ => h) (by simp)

lemma width_singleton_na (p : QPrice S v true k) (a : S) : p.width {a} = 0 := by
  apply le_antisymm _ (p.width_nonneg _)
  rw [← mul_le_mul_iff_of_pos_right (Real.log_pos one_lt_two), zero_mul]
  have h := p.singleton_upper a 1 (by simp)
  rw [map_one, logBot_one, scaleBot_zero, ← WithBot.coe_zero, WithBot.coe_le_coe] at h
  exact h

lemma width_singleton_arch (p : QPrice S v false k) (hv : v 2 = 2) (a : S) :
    p.width {a} = k := by
  have e : scaleBot k (logBot (v 2)) = ↑(k * Real.log 2) := by
    rw [hv, logBot_of_ne_zero (by norm_num), scaleBot_coe]
  rw [← mul_left_inj' (Real.log_pos one_lt_two).ne', ← WithBot.coe_eq_coe, ← e]
  apply le_antisymm
  · exact p.singleton_upper a 2 (by simp [hv])
  · rw [← p.pair_value, ← p.val_const (Layout.subsingle S Unit)]
    exact p.val_le_of_push ((Layout.atom a Bool).local_const _ ())
      (by simp)

end OAI.NumberTheory.RankCircuits.QPrice
