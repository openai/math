module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.SquaredDistance

/-!
# The four-point bound from approximate tripods

Realize a chord exactly and approximate the other distances. Taking arbitrarily accurate
approximations yields the sharp bound for squared distances in the real germ field.
-/

@[expose] public noncomputable section

open OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Growth

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
open OAI.NumberTheory.Transcendence.Schanuel CAT OAI.Analysis Filter Topology
open scoped Alphabet

variable {ι : Type*} {u : Ultrafilter ι}

/-- Radius corresponding to a finite square. -/
def rad (x : RealGerm u) : ℝ := √x.toReal

def Clear (x : RealGerm u) := x = algebraMap ℝ _ (rad x ^ 2)

lemma rad_nonneg (x : RealGerm u) : 0 ≤ rad x := Real.sqrt_nonneg _

lemma rad_eq {x : RealGerm u} {d : ℝ} (h : x = algebraMap ℝ _ (d^2)) (hd : 0 ≤ d) :
    rad x = d := by
  rw [rad, h, RealGerm.toReal_ofReal, Real.sqrt_sq hd]

lemma clear {x : RealGerm u} {d : ℝ} (h : x = algebraMap ℝ _ (d^2)) (hd : 0 ≤ d) :
    Clear x := by
  rw [Clear, rad_eq h hd]
  exact h

@[simp] lemma rad_zero : rad (0 : RealGerm u) = 0 := rad_eq (by simp) le_rfl

variable [StateSpace.Facts] {B : ScaledFamily ι} {X : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

universe v

/-- Approximate tripod realization at motor accuracy `ε`.
`P,Q,M` represent the left, right, middle markers,
`dP,dQ,dM` are target squared distances to the motor.
-/
structure Tripod (ε : ℝ) (P Q M : LimitState B X) (dP dQ dM : RealGerm B.U) where
  Y : Type v
  [metric : MetricSpace Y]
  [cat : Space Y]
  p : Y
  q : Y
  m : Y
  x : Y
  pq : P.sq Q = algebraMap ℝ _ (dist p q ^ 2)
  mp : M.sq P = algebraMap ℝ _ (dist m p ^ 2)
  mq : M.sq Q = algebraMap ℝ _ (dist m q ^ 2)
  p_clear : Clear dP
  q_clear : Clear dQ
  m_clear : Clear dM
  xp : dist x p ≤ rad dP + 4 * ε
  xq : dist x q ≤ rad dQ + 2 * ε
  xm : rad dM ≤ dist x m + 2 * ε

attribute [instance] Tripod.metric Tripod.cat

namespace Tripod

variable {P Q M : LimitState B X} {dP dQ dM : RealGerm B.U} {ε : ℝ}

private lemma mid (t : Tripod ε P Q M dP dQ dM) (h : M = P.geo Q halfTime) :
    t.m = chord t.p t.q halfTime := by
  subst M
  apply eq_chord
  · refine le_of_sq_le_sq (algebraMap_le_algebraMap (β := RealGerm B.U) |>.mp ?_)
      (mul_nonneg halfTime.2.1 dist_nonneg)
    rw [← t.mp, LimitState.sq_geo_left, mul_pow, map_mul, ← t.pq, map_pow]
  · refine le_of_sq_le_sq (algebraMap_le_algebraMap (β := RealGerm B.U) |>.mp ?_)
      (mul_nonneg (sub_nonneg.mpr halfTime.2.2) dist_nonneg)
    rw [← t.mq, LimitState.sq_geo_right, mul_pow, map_mul, ← t.pq, map_pow, map_sub, map_one]

private lemma inequality (t : Tripod ε P Q M dP dQ dM) (h : M = P.geo Q halfTime) :
    max 0 (rad dM - 2 * ε) ^ 2 ≤
      (rad dP + 4 * ε) ^ 2 / 2 + (rad dQ + 2 * ε) ^ 2 / 2 -
      rad (P.sq Q) ^ 2 / 4 := by
  have hm := pow_le_pow_left₀ (le_max_left _ _)
    (max_le dist_nonneg (sub_le_iff_le_add.mpr t.xm)) 2
  rw [t.mid h] at hm
  refine (hm.trans (cn ..)).trans ?_
  rw [coe_halfTime, rad_eq t.pq dist_nonneg]
  linear_combination (pow_le_pow_left₀ dist_nonneg t.xp 2) / 2 +
    (pow_le_pow_left₀ dist_nonneg t.xq 2) / 2

lemma limit (T : ∀ ε : ℝ, 0 < ε → Nonempty (Tripod ε P Q M dP dQ dM))
    (h : M = P.geo Q halfTime) :
    dM ≤ dP / 2 + dQ / 2 - P.sq Q / 4 := by
  have L : Continuous (fun ε => max 0 (rad dM - 2 * ε) ^ 2) := by fun_prop
  have R : Continuous (fun ε => (rad dP + 4 * ε) ^ 2 / 2 + (rad dQ + 2 * ε) ^ 2 / 2 -
      rad (P.sq Q) ^ 2 / 4) := by fun_prop
  have h0 := le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ))
    L.continuousWithinAt R.continuousWithinAt
    (mem_of_superset self_mem_nhdsWithin fun ε he => (T ε he).some.inequality h)
  obtain ⟨t⟩ := T 1 one_pos
  simp only [mul_zero, sub_zero, add_zero, max_eq_right (rad_nonneg _)] at h0
  replace h0 := (algebraMap_le_algebraMap (β := RealGerm B.U)).mpr h0
  rwa [map_sub, map_add, map_div₀, map_div₀, map_div₀, map_ofNat, map_ofNat,
    ← t.m_clear, ← t.p_clear, ← t.q_clear, ← clear t.pq dist_nonneg] at h0

end Tripod
end OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
