module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.FrameAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Family.FamilyTilt

/-!
# The two-direction vanishing lemma

Evaluate the two frames on a common nilpotent thickening. As long as
the two maps from the circle are close on a fixed finite set modulo
vertical parameter (and the vertical map specializes to constants),
multiplying gives zero if all mixed monomials of degree `w` in the two
parameters vanish.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Polynomial

variable {p : ℕ} [Fact p.Prime]

namespace Separation

section

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

private def slope (q : K[X]) (x y : A) :=
  ∑ n ∈ q.support, algebraMap K A (q.coeff n) *
    ∑ i ∈ Finset.range n, x^i * y^(n-1-i)

private lemma slope_self (q : K[X]) (x : A) :
    slope q x x = aeval x (derivative q) := by
  rw [derivative_apply]
  simp only [slope, geom_sum₂_self, Polynomial.sum, map_sum, map_mul, aeval_C,
    map_pow, aeval_X, map_natCast, mul_assoc]

private lemma slope_mul (q : K[X]) (x y : A) :
    slope q x y * (x - y) = aeval x q - aeval y q := by
  have e (z : A) :
      aeval z q = ∑ n ∈ q.support, algebraMap K A (q.coeff n) * z^n := by
    nth_rw 1 [as_sum_support_C_mul_X_pow q]
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
  rw [slope, Finset.sum_mul, e, e, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, geom_sum₂_mul, mul_sub]

private lemma map_slope {B : Type} [CommRing B] [Algebra K B]
    (f : A →ₐ[K] B) (q : K[X]) (x y : A) :
    f (slope q x y) = slope q (f x) (f y) := by
  simp only [slope, map_sum, map_mul, AlgHom.commutes, map_pow]

end

/-- If `x` specializes to a constant simple root and `y` specializes
sufficiently close to that constant, equality of the values of `q`
in the quotient implies equality. The constant terms need not make sense
on this quotient; we only require functions vanishing on specialization
to become nilpotent in the quotient. -/
lemma close_unique (q : ℚ_[p][X]) (hq : q.Separable) (a : Cp p)
    (ha : aeval a q = 0) :
    ∃ ε > (0 : ℝ),
      ∀ {Y : Type} [Nonempty Y] (S : Family p Y) [S.Full]
        {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ_[p] A]
        (θ : A →ₐ[ℚ_[p]] S.R) (r : A →+* B),
        Function.Surjective θ →
        (∀ x, θ x = 0 → IsNilpotent (r x)) →
        ∀ x y, (∀ i, θ x i = a) → (∀ i, dist (θ y i) a ≤ ε) →
        r (aeval x q) = r (aeval y q) → r x = r y := by
  let d := slope q a a
  have hd : 0 < ‖d‖ := by
    dsimp only [d]
    rw [norm_pos_iff, slope_self]
    intro hn
    obtain ⟨u, v, huv⟩ := hq
    have h := congrArg (aeval a) huv
    rw [map_add, map_mul, map_mul, ha, hn, mul_zero, mul_zero, add_zero, map_one] at h
    exact zero_ne_one h
  have hc : Continuous (slope q a : Cp p → Cp p) := by
    unfold slope
    fun_prop
  obtain ⟨δ, hδ, he⟩ := Metric.continuous_iff.mp hc a _ (half_pos hd)
  refine ⟨_, half_pos hδ, ?_⟩
  intro Y _ S _ A B _ _ _ θ r hθ hr x y hx hy h
  let z := slope q x y
  have u : IsUnit (θ z) := by
    apply S.isUnit_of_close _ d
    refine lt_of_le_of_lt (Family.R.norm_le (a := ‖d‖ / 2) ?_) (half_lt_self hd)
    intro i
    let f : S.R →ₐ[ℚ_[p]] Cp p :=
      { Family.R.eval i with commutes' := fun _ => rfl }
    change ‖f (θ z) - d‖ ≤ _
    rw [map_slope, map_slope, show f (θ x) = a from hx i, ← dist_eq_norm]
    exact (he _ ((hy i).trans_lt (half_lt_self hδ))).le
  obtain ⟨b, hb⟩ := u.exists_right_inv
  obtain ⟨w, rfl⟩ := hθ b
  have hu := (hr (1 - z*w) (by rw [map_sub, map_one, map_mul, hb, sub_self])).isUnit_one_sub
  rw [map_sub, map_one, sub_sub_cancel] at hu
  rw [← sub_eq_zero]
  apply hu.mul_right_inj.mp
  rw [mul_zero, ← map_sub, ← map_mul, mul_right_comm, slope_mul, map_mul, map_sub, h,
    sub_self, zero_mul]

end Separation

open ArithmeticGeometry.Langlands.FF

variable [Theory]

namespace Frame

local notation "t₀" => t p (Cp p) Region.unit

variable {w : ℕ}

lemma map_zero_of_dvd {A : Type} [CommRing A] (v : Circle p →+* A)
    (hv : v t₀ ^ w = 0) {x : Circle p} (hx : t₀^w ∣ x) : v x = 0 := by
  have h := map_dvd v hx
  rwa [map_pow, hv, zero_dvd_iff] at h

lemma Algebraic.agree [Theta] [TLaws] {x : Circle p} (hx : Algebraic w x) (hw : w ≠ 0) :
    ∃ ε > (0 : ℝ),
      ∀ {Y : Type} [Nonempty Y] (S : Family p Y) [S.Full]
        {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ_[p] A]
        (θ : A →ₐ[ℚ_[p]] S.R) (r : A →+* B),
        Function.Surjective θ →
        (∀ a, θ a = 0 → IsNilpotent (r a)) →
        ∀ v h : Circle p →ₐ[ℚ_[p]] A,
        r (v t₀) ^ w = 0 → r (h t₀) ^ w = 0 →
        (∀ i, θ (v x) i = theta p _ x) →
        (∀ i, dist (θ (h x) i) (theta p _ x) ≤ ε) →
        r (v x) = r (h x) := by
  obtain ⟨q, hq, hd⟩ := hx
  have ha : aeval (theta p _ x) q = 0 := by
    rw [aeval_algHom_apply]
    refine map_zero_of_dvd (theta p _).toRingHom ?_ hd
    simp [theta_t, hw]
  obtain ⟨ε, he, test⟩ := Separation.close_unique q hq _ ha
  refine ⟨ε, he, ?_⟩
  intro Y _ S _ A B _ _ _ θ r hθ hr v h hv hh eq close
  apply test S θ r hθ hr _ _ eq close
  rw [aeval_algHom_apply, aeval_algHom_apply]
  exact (map_zero_of_dvd (r.comp v.toRingHom) hv hd).trans
    (map_zero_of_dvd (r.comp h.toRingHom) hh hd).symm

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P Q : Matrix ι ι (Plus p)[X]}

lemma Split.zero (s : Split w P Q) {B : Type} [CommRing B]
    (v h : Circle p →+* B) (nil : ∀ i ≤ w, v t₀ ^ (w - i) * h t₀ ^ i = 0)
    (agree : ∀ i j, v (s.A i j) = h (s.A i j)) :
    (Q.map (jet p w)).map v * (P.map (jet p w)).map h = 0 := by
  have eq : s.D.map v * s.A.map h = 1 := by
    have eq : s.A.map v = s.A.map h := Matrix.ext agree
    rw [← eq, ← Matrix.map_mul]
    have e0 : (s.D * s.A - 1).map v = 0 :=
      Matrix.ext fun i j => map_zero_of_dvd v (by simpa using nil 0 (Nat.zero_le _)) (s.left i j)
    rwa [Matrix.map_sub _ (map_sub v), Matrix.map_one _ (map_zero v) (map_one v),
      sub_eq_zero] at e0
  rw [← mul_one ((Q.map _).map v), ← eq, ← mul_assoc, mul_assoc _ (s.A.map h),
    ← Matrix.map_mul, ← Matrix.map_mul]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hd := mul_dvd_mul (map_dvd v (s.col i k)) (map_dvd h (s.row k j))
  rw [map_pow, map_pow, nil _ (s.bound k), zero_dvd_iff] at hd
  exact hd

end Frame
end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
