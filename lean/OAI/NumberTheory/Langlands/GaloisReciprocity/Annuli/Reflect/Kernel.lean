module

import Mathlib.Topology.MetricSpace.Contracting

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc.Motion

/-!
# Small-disc Hensel lifting of simple roots
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands FF Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Reflect

section Bounds
open Polynomial

variable {R : Type}[NormedCommRing R][NormOneClass R][IsUltrametricDist R]
 {x y : R} {r : ℝ}

private lemma pow_bound (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (n : ℕ) :
    ‖x ^ (n + 1) - y ^ (n + 1)‖ ≤ r ^ n*‖x - y‖ := by
  have pos : 0 ≤ r := (norm_nonneg _).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ y (n + 1),
       ← sub_add_sub_cancel (x ^ (n + 1) * x) (x ^ (n + 1) * y), ← mul_sub, ← sub_mul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (norm_mul_le _ _).trans ?_
      exact mul_le_mul_of_nonneg_right
        ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)) (norm_nonneg _)
    · refine (norm_mul_le _ _).trans ((mul_le_mul ih hy (norm_nonneg _) (by positivity)).trans ?_)
      rw [pow_succ]; exact le_of_eq (by ring)

private lemma small_lip (Q : R[X]) (pos : 0 < r) (h : r ≤ 1)
    (lin : ‖Q.coeff 1‖ ≤ 1 / 2) (tail : ∀ n, ‖Q.coeff (n + 2)‖*r ≤ 1 / 2)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    dist (Q.eval x) (Q.eval y) ≤ 1 / 2 * dist x y := by

  rw [dist_eq_norm, dist_eq_norm, eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  rintro (_|n) _
  · simp
  rw [← mul_sub]
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (pow_bound hx hy n)
    (norm_nonneg _)).trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  cases n with
  | zero => simpa using lin
  | succ n => exact (mul_le_mul_of_nonneg_left
     (pow_le_of_le_one pos.le h (Nat.succ_ne_zero n)) (norm_nonneg _)).trans (tail n)

private lemma fixed [CompleteSpace R] (Q : R[X]) (pos : 0 < r) (h : r ≤ 1)
    (lin : ‖Q.coeff 1‖ ≤ 1 / 2) (tail : ∀ n, ‖Q.coeff (n + 2)‖*r ≤ 1 / 2)
    (zero : ‖Q.coeff 0‖ ≤ r)
    {s : Set R} (hs : IsClosed s) (z : (0 : R) ∈ s) (m : Set.MapsTo (fun x => Q.eval x) s s) :
    ∃ x ∈ s, ‖x‖ ≤ r ∧ Q.eval x = x ∧ ∀ y, ‖y‖ ≤ r → Q.eval y = y → y = x := by
  let S := s ∩ {x| ‖x‖ ≤ r}
  have : CompleteSpace S := (hs.inter (isClosed_le continuous_norm continuous_const)).completeSpace_coe
  have zn : ‖(0 : R)‖ ≤ r := by simpa using pos.le
  have : Nonempty S := ⟨⟨0, z, zn⟩⟩

  let f (x : S) : S := ⟨Q.eval x.val, m x.property.1, by
    change ‖Q.eval x.val‖ ≤ r
    have d := small_lip Q pos h lin tail x.property.2 zn
    rw [dist_zero_right] at d
    rw [coeff_zero_eq_eval_zero] at zero
    exact Paint.follow (d.trans ((mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans x.property.2)) zero⟩
  have lip : ContractingWith (1 / 2) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    push_cast
    exact small_lip Q pos h lin tail x.property.2 y.property.2
  let x := lip.fixedPoint f
  have e : Q.eval x.val = x.val := congrArg Subtype.val (show f x = x from lip.fixedPoint_isFixedPt)
  refine ⟨x.val, x.property.1, x.property.2, e, fun y hy ey => ?_⟩
  have d := small_lip Q pos h lin tail hy x.property.2
  rw [ey, e] at d
  exact dist_le_zero.mp (by linarith)

end Bounds

open Polynomial Disc Paint
variable {p : ℕ}[Fact p.Prime][Theory][Theta][Divisors]

private lemma faint (x : Hub p) (h : theta p _ x = 0) {r : ℝ} (pos : 0 < r) :
    ∀ᶠ a : ℕ in atTop, ‖arrive p a x‖<r := by
  have t : Tendsto (fun a : ℕ => pRad p a) atTop (𝓝 0) := by
    simp only [pRad, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]
    exact
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_p p)).inv_tendsto_atTop
  have u := t.mul_const ‖x‖
  rw [zero_mul] at u
  filter_upwards [u.eventually (gt_mem_nhds pos)] with a k
  exact (shrink p a x h).trans_lt k

private lemma invert (g : Hub p) (h : theta p _ g ≠ 0) :
    ∀ᶠ a : ℕ in atTop, IsUnit (arrive p a g) := by
  obtain ⟨b, e, _⟩ := theta_lift p (theta p _ g)⁻¹
  filter_upwards [faint (g * b - 1) (by rw [map_sub, map_mul, e, mul_inv_cancel₀ h, map_one, sub_self])
     zero_lt_one] with a k
  rw [map_sub, map_mul, map_one] at k
  have u : IsUnit (arrive p a g * arrive p a b) :=
    ⟨Units.ofNearby 1 _ (by simpa using k), rfl⟩
  exact isUnit_of_mul_isUnit_left u

private lemma fixed_arrive (Q : (Hub p)[X])
    (lin : theta p _ (Q.coeff 1) = 0) (zero : theta p _ (Q.coeff 0) = 0) :
    ∀ᶠ a : ℕ in atTop, let T := Q.map (arrive p a).toRingHom
   ∃ (r : ℝ) (x : Pad p a), 0 < r ∧ ev p a x = 0 ∧ ‖x‖ ≤ r ∧
      T.eval x = x ∧ ∀ y, ‖y‖ ≤ r → T.eval y = y → y = x := by

  let B := 1+∑ i ∈ Q.support, ‖Q.coeff i‖
  have b : 0 < B := by unfold B; positivity
  let r := min 1 (1 / 2 / B)
  have pos : 0 < r := by unfold r; positivity
  filter_upwards [faint _ lin (show (0 : ℝ) < 1 / 2 by norm_num), faint _ zero pos] with a h k
  intro T
  have cont : Continuous (ev p a) := AddMonoidHomClass.continuous_of_bound _ 1
    (fun x => by simpa using eval_norm p a x)
  refine Exists.elim (fixed T pos (min_le_left ..)
    (by rw [show T = Q.map _ from rfl, coeff_map]; exact h.le)
    ?_ (by dsimp [T]; rw [coeff_map]; exact k.le)
    (isClosed_eq cont (continuous_const (y := 0))) (map_zero _) ?_) (fun x h => ⟨_, x, pos, h⟩)
  · intro n
    have d (i) : ‖Q.coeff i‖ ≤ B := by
      by_cases m : i ∈ Q.support
      · exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
         (f := fun j => ‖Q.coeff j‖) (fun _ _ => norm_nonneg _) m)
      · simp only [mem_support_iff, not_not] at m
        rw [m, norm_zero]; exact b.le
    dsimp [T]
    rw [coeff_map]
    refine (mul_le_mul_of_nonneg_right ((arrive_norm ..).trans (d _)) pos.le).trans ?_
    rw [mul_comm]; exact (le_div_iff₀ b).mp (min_le_right ..)
  · intro x e
    change (ev p a).toRingHom x = 0 at e
    change (ev p a).toRingHom (T.eval x) = 0
    rw [← eval_map_apply, e, ← coeff_zero_eq_eval_zero, coeff_map]
    dsimp only [T]
    rw [coeff_map]
    exact (ev_arrive ..).trans zero

/-- Above a simple scalar root, construct isolated Pad roots, fixed under small motions. -/
lemma bud_root [WittData](P : ℚ_[p][X]) (x : Cp p) (h : aeval x P = 0)
    (d : aeval x (derivative P) ≠ 0) :
    ∀ᶠ a : ℕ in atTop, ∃ y, ev p a y = x ∧ aeval y P = 0 ∧
      ∀ᶠ j in germ p, stir a j y = y := by
  obtain ⟨b, e, _⟩ := theta_lift p x
  obtain ⟨g, f, _⟩ := theta_lift p (aeval x (derivative P))⁻¹
  let Q := X - C g * taylor b (P.map (algebraMap _ _))
  have l : theta p _ (Q.coeff 1) = 0 := by
    dsimp only [Q]
    rw [coeff_sub, coeff_X_one, coeff_C_mul, taylor_coeff_one, map_sub, map_one,
      _root_.map_mul, f, derivative_map]

    rw [eval_map_algebraMap, ← aeval_algHom_apply, e, inv_mul_cancel₀ d, sub_self]
  have t : theta p _ (Q.coeff 0) = 0 := by
    dsimp only [Q]
    rw [coeff_sub, coeff_X_zero, coeff_C_mul, taylor_coeff_zero, map_sub, map_zero,
      _root_.map_mul, eval_map_algebraMap, ← aeval_algHom_apply, e, h, mul_zero, sub_self]
  filter_upwards [fixed_arrive Q l t, invert g (by rw [f]; exact inv_ne_zero d)] with a ha unit
  obtain ⟨r, z, pos, ez, bz, fz, uz⟩ := ha
  have eq (y) :
     (Q.map (arrive p a).toRingHom).eval y = y ↔ aeval (y + arrive p a b) P = 0 := by
    have m : (arrive p a).toRingHom.comp (algebraMap ℚ_[p] _) = algebraMap _ _ :=
      RingHom.ext fun _ => (arrive p a).commutes _
    dsimp only [Q]
    rw [Polynomial.map_sub, map_X, Polynomial.map_mul, map_C, map_taylor, Polynomial.map_map, m,
      eval_sub, eval_X, eval_mul, eval_C, taylor_eval, eval_map_algebraMap, sub_eq_self]
    exact unit.mul_right_eq_zero
  let y := z + arrive p a b
  have root : aeval y P = 0 := (eq _).mp fz
  refine ⟨y, by rw [show y = _ from rfl, map_add, ez, ev_arrive, e, zero_add], root, ?_⟩
  filter_upwards [(stir_tendsto p a y).eventually (Metric.closedBall_mem_nhds y pos)]
    with j hj
  have norm : ‖stir a j y - arrive p a b‖ ≤ r := by
    rw [← dist_eq_norm]
    exact stride hj (by simpa [dist_eq_norm, y] using bz)
  exact sub_eq_iff_eq_add.mp (uz _ norm ((eq _).mpr
    (by rw [sub_add_cancel, aeval_algHom_apply, root, map_zero])))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Reflect
