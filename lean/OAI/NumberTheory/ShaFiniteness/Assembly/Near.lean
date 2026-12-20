module

public import OAI.NumberTheory.ShaFiniteness.Assembly.Trial

/-!
# Replacing a charge by the exact test
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR Ops Terminal

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

def Near (s : Site w B) (t : ℚ) (test Q : V → s.X) (b : ℝ) : Prop :=
  (∑ v, w v * dist (shift (Q v) b) (dil (scale t) (test v))) ≤ scale t / 1e50

namespace Near
variable {s : Site w B} {t : ℚ} {test Q : V → s.X} {b : ℝ}

lemma of_forall (h : ∀ v, dist (shift (Q v) b) (dil (scale t) (test v)) ≤ scale t / 1e50) :
    Near s t test Q b :=
  (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (s.w_pos v).le).trans
    (by rw [← Finset.sum_mul, s.w_sum, one_mul])

variable (h : Near s t test Q b)
include h

lemma signal {A : s.X} (ht : len A = 0) (ha : size A = 1) (htest : ∀ v, pair (test v) A = 0) :
    -(scale t / 1e50) ≤ ∑ v, w v * pair (Q v) A := by
  refine (neg_le_neg h).trans ?_
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum fun v _ => ?_
  rw [← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (s.w_pos v).le
  simpa only [ha, mul_one, pair_shift_left, ht, mul_zero, add_zero,
      pair_dil_left (scale_pos t).le, htest, sub_zero] using
    (abs_le.mp (abs_pair_sub_left (shift (Q v) b) (dil (scale t) (test v)) A)).1

lemma price :
    dist (shift (s.price Q) b) (dil (scale t) (s.leaf test t)) ≤ scale t / 1e50 := by
  rw [Site.leaf, dil_inv_dil (scale_pos _)]
  have h' := (s.law.lip _ _).trans h
  rwa [s.law.cash, ← Finset.sum_mul, s.w_sum, one_mul] at h'

lemma close {n k} {M : Type 1} [RankLat M] {d : ℝ} {moves : Moves n k}
    (p : Projection s.meter moves M d)
    {x : F M} (hx : dist x (p.showFlag (s.price Q)) ≤ √d * (scale t / 2)) :
    dist (shift x b) (dil (scale t) (p.showFlag (s.leaf test t))) ≤ √d * scale t := by
  refine (dist_triangle _ (shift (p.showFlag (s.price Q)) b) _).trans ?_
  rw [dist_shift]
  have h' := (p.grade.toPush.lipschitz_push (X := s.X) (Y := F M)).dist_le_mul
    (shift (s.price Q) b) (dil (scale t) (s.leaf test t))
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), p.grade.toPush.push_shift,
    p.grade.toPush.push_dil] at h'
  refine (add_le_add hx (h'.trans (mul_le_mul_of_nonneg_left h.price
    (Real.sqrt_nonneg d)))).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [scale_pos t]) (Real.sqrt_nonneg _)

end Near
end Assembly
end OAI.NumberTheory.ShaFiniteness
