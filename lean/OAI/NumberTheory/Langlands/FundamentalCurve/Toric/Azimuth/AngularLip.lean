module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Chorus
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Azimuth.Orientation

/-!
# Angular error propagation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace Azimuth
variable {k m : ℕ} (p : Azimuth k)

lemma lip_mul (x y z w) :
    dist (p.pos (x*y)) (p.pos (z*w)) ≤ dist (p.pos x) (p.pos z) + dist (p.pos y) (p.pos w) := by
  refine (dist_triangle _ (p.pos (z*y)) _).trans ?_
  simp only [dist_eq]
  simp

lemma lip_inv (x y) :
    dist (p.pos x⁻¹) (p.pos y⁻¹) = dist (p.pos x) (p.pos y) := by
  rw [dist_comm,dist_eq,dist_eq,show y⁻¹ / x⁻¹ = x/y by simp [div_eq_mul_inv,mul_comm]]

lemma lip_pow (x y) (n : ℕ) :
    dist (p.pos (x^n)) (p.pos (y^n)) ≤ n * dist (p.pos x) (p.pos y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (p.lip_mul ..).trans (add_le_add ih le_rfl)

lemma lip_zpow (x y) (n : ℤ) :
    dist (p.pos (x^n)) (p.pos (y^n)) ≤ |(n:ℝ)| * dist (p.pos x) (p.pos y) := by
  cases n with
  | ofNat n => simpa using p.lip_pow x y n
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by omega, zpow_neg,zpow_neg,lip_inv,
        zpow_natCast,zpow_natCast,Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (by positivity)]
    exact p.lip_pow ..

lemma lip_prod {J : Type} (x y : J → Loop k) (t : Finset J) :
    dist (p.pos (∏ i ∈ t, x i)) (p.pos (∏ i ∈ t, y i)) ≤
      ∑ i ∈ t, dist (p.pos (x i)) (p.pos (y i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact (p.lip_mul ..).trans (add_le_add le_rfl ih)

lemma lip_skew (x y) (a : Twin m) {D : ℝ} (h : dist (p.pos x) (p.pos y) ≤ D) :
    dist (p.pos (skewTo x a)) (p.pos (skewTo y a)) ≤ 2^m * D := by
  refine (p.lip_zpow x y (skew a)).trans (mul_le_mul ?_ h dist_nonneg (by positivity))
  have e : |skew a| ≤ ((2^m:ℕ):ℤ) := by rw [skew,abs_le]; constructor <;> omega
  exact_mod_cast e

lemma lip_key {s : Spin} (p : Azimuth s.k) {M D : ℝ} (M0 : 0 ≤ M)
    (e : Fin s.d → ℤ) (he : ∀ i, |(e i : ℝ)| ≤ M) (x y : s.posn)
    (h : ∀ i, dist (p.pos (x i)) (p.pos (y i)) ≤ D) :
    dist (p.pos (key e x)) (p.pos (key e y)) ≤ (s.d * M) * D := by
  unfold key
  refine (p.lip_prod _ _ _).trans ?_
  exact (Finset.sum_le_card_nsmul _ _ (M*D) (fun i _ =>
    (p.lip_zpow ..).trans (mul_le_mul (he i) (h i) dist_nonneg M0))).trans
      (by simp [mul_assoc])

end Azimuth
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
