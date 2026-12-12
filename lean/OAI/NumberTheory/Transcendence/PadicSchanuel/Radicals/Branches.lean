module

public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Tame radicals and cyclic binomial products

We choose the root of 1 + z in a given local branch and relate roots in
power series rings to rational binomial series. The product over a cyclic
orbit is multiplicative in its exponent vector.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals

/-! ## Branch convention -/

/-- `N`th roots of `1+z`, `|z|<1`, live in ℂ for all absolute values.
The branch convention only concerns these tame places. -/
def Tame (N : ℕ) (v : AbsoluteValue ℂ ℝ) : Prop :=
  (∀ z, v z = ‖z‖) ∨ (IsNonarchimedean v ∧ v N = 1)

/-- Principal branch over the disk based at one. -/
structure Branch (N : ℕ) (v : AbsoluteValue ℂ ℝ) (z r : ℂ) : Prop where
  tame : Tame N v
  small : v z < 1
  pow : r ^ N = 1 + z
  arch : (∀ y, v y = ‖y‖) → r = Complex.exp (Complex.log (1+z) / N)
  finite : IsNonarchimedean v → v (r - 1) < 1

def branchRoot (N : ℕ) (v : AbsoluteValue ℂ ℝ) (z : ℂ) : ℂ :=
  Classical.epsilon (Branch N v z)

section

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ}

lemma near_value (hv : IsNonarchimedean v) {x : K}
    (hx : v (x - 1) < 1) : v x = 1 := by
  have h : v (x - 1) < v 1 := by rwa [map_one]
  rw [← sub_add_cancel x 1, hv.add_eq_max_of_ne v.map_neg h.ne, max_eq_right h.le, map_one]

lemma near_mul (hv : IsNonarchimedean v) {x y : K}
    (hx : v (x - 1) < 1) (hy : v (y - 1) < 1) : v (x * y - 1) < 1 := by
  rw [show x*y-1 = x*(y-1)+(x-1) by ring]
  refine (hv _ _).trans_lt (max_lt ?_ hx)
  rwa [map_mul, near_value hv hx, one_mul]

lemma near_pow (hv : IsNonarchimedean v) {x : K}
    (hx : v (x - 1) < 1) (i : ℕ) : v (x ^ i - 1) < 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ]; exact near_mul hv ih hx

lemma near_pow_sub (hv : IsNonarchimedean v) {N : ℕ}
    (hN : v N = 1) {x y : K} (hx : v (x - 1) < 1) (hy : v (y - 1) < 1) :
    v (x ^ N - y ^ N) = v (x - y) := by
  have hpos : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
  rw [← geom_sum₂_mul, map_mul]
  let S := ∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i)
  have h : v (S - N) < v N := by
    rw [hN]
    have E : S - N = ∑ i ∈ Finset.range N, (x ^ i * y ^ (N - 1 - i) - 1) := by
      simp [S, Finset.sum_sub_distrib]
    rw [E]
    obtain ⟨i, _, hi⟩ := hv.finset_image_add_of_nonempty
      (fun i => x ^ i * y ^ (N - 1 - i) - 1)
      ⟨0, Finset.mem_range.mpr hpos⟩
    exact hi.trans_lt (near_mul hv (near_pow hv hx _) (near_pow hv hy _))
  have E : v S = 1 := by
    rw [← sub_add_cancel S N, hv.add_eq_max_of_ne v.map_neg h.ne, max_eq_right h.le, hN]
  rw [E, one_mul]

lemma near_pow_inj (hv : IsNonarchimedean v) {N : ℕ}
    (hN : v N = 1) {x y : K} (hx : v (x - 1) < 1) (hy : v (y - 1) < 1)
    (h : x ^ N = y ^ N) : x = y := by
  have := (near_pow_sub hv hN hx hy).symm
  rwa [h, sub_self, map_zero, map_eq_zero, sub_eq_zero] at this

lemma near_pow_eq_one (hv : IsNonarchimedean v) {N : ℕ}
    (hN : v N = 1) {x : K} (hx : v (x - 1) < 1) (h : x ^ N = 1) : x = 1 :=
  near_pow_inj hv hN hx (by simp) (by simpa using h)

end

section

variable {N : ℕ} {v : AbsoluteValue ℂ ℝ} {z r s : ℂ}

lemma not_arch (hv : IsNonarchimedean v) : ¬ (∀ y, v y = ‖y‖) := by
  intro h
  have cyclicRadicalProduct := hv 1 1
  rw [h, h] at cyclicRadicalProduct
  norm_num at cyclicRadicalProduct

lemma plus_ne (hz : v z < 1) : 1 + z ≠ 0 := by
  intro h
  rw [show z = -1 by linear_combination h, v.map_neg, map_one] at hz
  exact lt_irrefl _ hz

lemma Branch.unique (hr : Branch N v z r) (hs : Branch N v z s) : r = s := by
  rcases hr.tame with h|⟨h, hN⟩
  · rw [hr.arch h, hs.arch h]
  · exact near_pow_inj h hN (hr.finite h) (hs.finite h) (hr.pow.trans hs.pow.symm)

lemma Branch.of_finite (hv : IsNonarchimedean v) (hN : v N = 1)
    (hz : v z < 1) (hr : r ^ N = 1 + z) (hr' : v (r - 1) < 1) :
    Branch N v z r :=
  ⟨Or.inr ⟨hv,hN⟩, hz, hr, fun h => (not_arch hv h).elim, fun _ => hr'⟩

variable [NeZero N]

lemma Branch.ne (hr : Branch N v z r) : r ≠ 0 := by
  intro e
  exact plus_ne hr.small (by rw [← hr.pow, e, zero_pow (NeZero.ne N)])

lemma Branch.of_arch (hv : ∀ y, v y = ‖y‖) (hz : v z < 1) :
    Branch N v z (Complex.exp (Complex.log (1+z) / N)) :=
  ⟨Or.inl hv, hz, by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne N),
        Complex.exp_log (plus_ne hz)],
   fun _ => rfl, fun h => (not_arch h hv).elim⟩

open Polynomial in
lemma exists_near (hz : v z < 1) :
    ∃ r : ℂ, r ^ N = 1 + z ∧ v (r - 1) < 1 := by
  let P := X ^ N - C (1 + z)
  have hm : P.Monic := monic_X_pow_sub_C _ (NeZero.ne N)
  by_contra! h
  apply hz.not_ge
  rw [← v.map_neg, show -z = P.eval 1 by simp [P],
      (IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hm]
  have aux (s : Multiset ℂ) (hs : ∀ x ∈ s, 1 ≤ v x) : 1 ≤ v s.prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      rw [Multiset.prod_cons, map_mul]
      simp only [Multiset.mem_cons, forall_eq_or_imp] at hs
      exact one_le_mul_of_one_le_of_one_le hs.1 (ih hs.2)
  apply aux
  intro x hx
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  rw [← v.map_neg, neg_sub]
  exact h r (by simpa [IsRoot, P, sub_eq_zero] using (mem_roots hm.ne_zero).mp hr)

lemma Branch.exists_unique (hv : Tame N v) (hz : v z < 1) :
    ∃! r, Branch N v z r := by
  have Ex : ∃ r, Branch N v z r := by
    rcases hv with h|⟨h,hN⟩
    · exact ⟨_, Branch.of_arch h hz⟩
    · obtain ⟨r, hr, hr'⟩ := exists_near (N := N) hz
      exact ⟨r, Branch.of_finite h hN hz hr hr'⟩
  obtain ⟨r, hr⟩ := Ex
  exact ⟨r, hr, fun _ hs => hr.unique hs |>.symm⟩

lemma branchRoot_spec (hv : Tame N v) (hz : v z < 1) :
    Branch N v z (branchRoot N v z) :=
  Classical.epsilon_spec (Branch.exists_unique hv hz).exists

end

/-! ## Formal radicals -/

variable {N : ℕ}

open PowerSeries

lemma eq_of_pow {F : Type*} [Field F] [CharZero F]
    {x y : F⟦X⟧} [NeZero N]
    (hc : constantCoeff x = constantCoeff y)
    (hne : constantCoeff x ≠ 0)
    (h : x ^ N = y ^ N) : x = y := by
  rw [← sub_eq_zero, ← geom_sum₂_mul, mul_eq_zero] at h
  apply sub_eq_zero.mp
  refine h.resolve_left fun h0 => ?_
  have hh := congrArg constantCoeff h0
  simp only [map_sum, map_mul, map_pow, ← hc, geom_sum₂_self, map_zero] at hh
  exact (mul_ne_zero (by exact_mod_cast NeZero.ne N) (pow_ne_zero _ hne)) hh

lemma binomialSeries_pow (q : ℚ) (n : ℕ) :
    PowerSeries.binomialSeries ℂ q ^ n =
      PowerSeries.binomialSeries ℂ (q * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, binomialSeries_add]

lemma coeff_pow_root [NeZero N] {t : ℂ⟦X⟧} {ℓ : ℕ} {a : ℂ}
    (hc : constantCoeff t = 1)
    (h : t ^ N = (1 + C a * X) ^ ℓ)
    (i k : ℕ) :
    coeff i (t ^ k) = a ^ i * (Ring.choose ((ℓ:ℚ)*k/N) i : ℚ) := by
  have E : t = rescale a (PowerSeries.binomialSeries ℂ ((ℓ:ℚ)/N)) := by
    apply eq_of_pow (N := N)
    · rw [hc, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
          coeff_zero_eq_constantCoeff_apply]; simp
    · simp [hc]
    · rw [h, ← map_pow, binomialSeries_pow,
          div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne N), binomialSeries_nat]
      simp
  rw [E, ← map_pow, binomialSeries_pow, div_mul_eq_mul_div,
      coeff_rescale, binomialSeries_coeff, Rat.smul_def, mul_one]

/-- Forward difference. -/
def cyclicDifference {A : Type*} [Sub A] (j : ZMod N → A) (b : ZMod N) : A :=
  j (b+1) - j b

variable [NeZero N]

/-- Product of formal radicals indexed by one orbit of sheets. The bet is
there's strong arithmetic savings in the product vs individual factors.
-/
def cyclicRadicalProduct (ζ : ℂ) (j : ZMod N → ℤ) : ℂ⟦X⟧ :=
  ∏ b, rescale (-(ζ ^ (-b).val)) (PowerSeries.binomialSeries ℂ ((j b:ℚ)/N))

lemma map_cyclicRadicalProduct (σ : ℂ →+* ℂ) (ζ : ℂ) (j : ZMod N → ℤ) :
    map σ (cyclicRadicalProduct ζ j) = cyclicRadicalProduct (σ ζ) j := by
  rw [cyclicRadicalProduct,cyclicRadicalProduct,map_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  ext i
  simp only [coeff_map, coeff_rescale, binomialSeries_coeff, Rat.smul_def,
    map_mul, map_neg, map_pow, mul_one, map_ratCast]

lemma map_coeff_cyclicRadicalProduct {F : Type*} [FunLike F ℂ ℂ] [RingHomClass F ℂ ℂ]
    (σ : F) (ζ : ℂ) (j : ZMod N → ℤ) (i : ℕ) :
    σ (coeff i (cyclicRadicalProduct ζ j)) = coeff i (cyclicRadicalProduct (σ ζ) j) :=
  (coeff_map (σ : ℂ →+* ℂ) i _).symm.trans (by rw [map_cyclicRadicalProduct]; rfl)

@[simp] lemma constantCoeff_cyclicRadicalProduct (ζ : ℂ) (j : ZMod N → ℤ) :
    constantCoeff (cyclicRadicalProduct ζ j) = 1 := by
  rw [cyclicRadicalProduct, map_prod]
  refine Finset.prod_eq_one fun b _ => ?_
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
      coeff_zero_eq_constantCoeff_apply]; simp

lemma cyclicRadicalProduct_add (ζ : ℂ) (j k : ZMod N → ℤ) :
    cyclicRadicalProduct ζ (j+k) = cyclicRadicalProduct ζ j * cyclicRadicalProduct ζ k := by
  simp only [cyclicRadicalProduct, Pi.add_apply, Int.cast_add, add_div, binomialSeries_add,
    map_mul, Finset.prod_mul_distrib]

@[simp] lemma cyclicRadicalProduct_zero (ζ : ℂ) : cyclicRadicalProduct ζ (0 : ZMod N → ℤ) = 1 := by
  simp [cyclicRadicalProduct]

lemma cyclicRadicalProduct_nsmul (ζ : ℂ) (j : ZMod N → ℤ) (n : ℕ) :
    cyclicRadicalProduct ζ (n • j) = cyclicRadicalProduct ζ j ^ n := by
  induction n with
  | zero => rw [zero_smul, cyclicRadicalProduct_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, cyclicRadicalProduct_add, ih, pow_succ]

end OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals
