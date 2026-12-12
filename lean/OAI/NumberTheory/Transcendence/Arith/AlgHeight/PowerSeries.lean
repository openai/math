module

public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Height of polynomial expressions in power series

If a family of power series has joint affine height through degree n at most
A + Bn, applying integer polynomials of degree d costs (apart from archimedean
overheads) dA + Bn times the appropriate harmonic factor on the second term:
instead of d separate charges for a full through-degree-n list, sort the
orders of the participating coefficients. Their sum is at most n.

Includes local and global versions.
-/

@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.Transcendence.Arith

open Real
open scoped MvPolynomialNorm

variable {ι κ K : Type*}

/-- If the orders sum to at most n, they can be arranged so that the i-th is
at most floor(n/i), counting from 1. -/
lemma exists_sorted_orders [Fintype ι] {n : ℕ} (f : ι → ℕ) (h : ∑ i, f i ≤ n) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, ∀ i, f (e i) ≤ n / (i.val + 1) := by
  let a := (Fintype.equivFin ι).symm
  let g := OrderDual.toDual ∘ f ∘ a
  let e := (Tuple.sort g).trans a
  have he : Antitone (f ∘ e) := Tuple.monotone_sort g
  refine ⟨e, fun i => (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
  calc
    _ = ∑ _j ∈ Iic i, f (e i) := by simp [mul_comm]
    _ ≤ ∑ j ∈ Iic i, f (e j) := sum_le_sum fun _ hj => he (mem_Iic.mp hj)
    _ ≤ ∑ j, f (e j) := sum_le_sum_of_subset (subset_univ _)
    _ ≤ n := (e.sum_comp f).trans_le h

namespace Emb

variable [Field K] (v : Emb K)

lemma abv_sum_intCast_mul_le {s : Finset ι} {c : ι → ℤ} {x : ι → K} {a b : ℝ}
    (hb : ∑ i ∈ s, ‖c i‖ ≤ exp b)
    (h : ∀ i ∈ s, v.abv (x i) ≤ exp a) :
    v.abv (∑ i ∈ s, (c i : K) * x i) ≤ exp (v.arch b + a) := by
  by_cases hv : v.base = none
  · rw [arch, ite_eq_left hv, exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (exp_nonneg _))
    rw [sum_mul]
    refine (v.abv.sum_le ..).trans (sum_le_sum fun i hi => ?_)
    rw [map_mul, v.abv_intCast_of_base hv]
    exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)
  · have ha : v.arch b = v.arch (log s.card) := by simp [arch, hv]
    rw [ha]
    refine v.abv_sum_le fun i hi => ?_
    rw [map_mul]
    have hint : v.abv (c i : K) ≤ 1 :=
      (v.isNonarchimedean hv).apply_intCast_le_one (map_zero_le v.abv 1)
        (map_one v.abv) (by simp)
    exact (mul_le_of_le_one_left (v.abv.nonneg _) hint).trans (h i hi)

variable {d n : ℕ} {b : ℕ → ℝ} {B : ℝ}

/-- Cost of a d-factor product with individual grades summing to at most n. -/
lemma abv_gradedProd_le [Fintype ι] {x : ι → K} (f : ι → ℕ)
    (hd : Fintype.card ι ≤ d) (hf : ∑ i, f i ≤ n)
    (hb : ∀ k < d, 0 ≤ b k)
    (hx : ∀ k < d, ∀ i, f i ≤ n / (k+1) → v.abv (x i) ≤ exp (b k + B * f i)) :
    v.abv (∏ i, x i) ≤ exp ((∑ k ∈ range d, b k) + B * (∑ i, f i : ℕ)) := by
  obtain ⟨e, he⟩ := exists_sorted_orders f hf
  rw [← e.prod_comp x]
  calc
    _ ≤ exp (∑ k : Fin (Fintype.card ι), (b k.val + B * f (e k))) :=
      v.abv_prod_le fun k _ => hx _ (k.isLt.trans_le hd) _ (he k)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, e.sum_comp, Fin.sum_univ_eq_sum_range]
      exact exp_le_exp.mpr (add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono hd)
        fun k hk _ => hb k (mem_range.mp hk)) le_rfl)

lemma abv_coeff_prod_le [Fintype ι] {x : ι → PowerSeries K}
    (hd : Fintype.card ι ≤ d) (hb : ∀ k < d, 0 ≤ b k)
    (hx : ∀ k < d, ∀ i j, j ≤ n / (k+1) →
      v.abv (PowerSeries.coeff j (x i)) ≤ exp (b k + B * j))
    {m : ℕ} (hm : m ≤ n) :
    v.abv (PowerSeries.coeff m (∏ i, x i)) ≤
      exp (v.arch (d + n) + ((∑ k ∈ range d, b k) + B * m)) := by
  classical
  rw [PowerSeries.coeff_prod]
  apply v.abv_sum_le_of_card
  · rw [card_finsuppAntidiag_nat_eq_choose, card_univ]
    calc
      _ ≤ ((2^(d+n) : ℕ) : ℝ) := Nat.cast_le.mpr ((Nat.choose_le_two_pow ..).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
      _ ≤ _ := by
        rw [Nat.cast_pow, ← Nat.cast_add, ← mul_one (↑(d+n) : ℝ), exp_nat_mul]
        have : ((2:ℕ):ℝ) ≤ exp 1 := by simpa [one_add_one_eq_two] using add_one_le_exp (1:ℝ)
        exact pow_le_pow_left₀ (by positivity) this _
  · intro f hf
    have he := (mem_finsuppAntidiag.mp hf).1
    have h := v.abv_gradedProd_le f hd (he.trans_le hm) hb
      fun k hk i => hx k hk i (f i)
    rwa [he] at h

lemma abv_coeff_aeval_le {x : ι → PowerSeries K}
    (hb : ∀ k < d, 0 ≤ b k)
    (hx : ∀ k < d, ∀ i j, j ≤ n / (k+1) →
      v.abv (PowerSeries.coeff j (x i)) ≤ exp (b k + B * j))
    {p : MvPolynomial ι ℤ} {h : ℝ}
    (hd : p.totalDegree ≤ d) (hp : ‖p‖ ≤ exp h)
    {m : ℕ} (hm : m ≤ n) :
    v.abv (PowerSeries.coeff m (MvPolynomial.aeval x p)) ≤
      exp (v.arch (h + d + n) + ((∑ k ∈ range d, b k) + B * m)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum,
    add_assoc h, arch_add, add_assoc]
  have hk (z : ℤ) (q : PowerSeries K) :
      PowerSeries.coeff m (algebraMap ℤ (PowerSeries K) z * q) =
        (z:K) * PowerSeries.coeff m q := by rw [eq_intCast, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  simp only [hk]
  apply v.abv_sum_intCast_mul_le
  · rwa [← MvPolynomial.norm_eq_sum]
  · intro f hf
    let y (i : Σ j : f.support, Fin (f j)) := x i.fst
    have he : ∏ j ∈ f.support, x j ^ f j = ∏ i, y i := by
      simpa [Fintype.prod_sigma, y] using (prod_attach f.support (fun j => x j ^ f j)).symm
    rw [he]
    apply v.abv_coeff_prod_le _ hb (fun k hk i => hx k hk i.fst) hm
    simpa [Fintype.card_sigma] using ((sum_attach f.support f).trans_le
      ((MvPolynomial.le_totalDegree hf).trans hd))

/-- If a linear bound is available in this absolute value, no harmonic sum
is needed. The slope need not be positive. -/
lemma abv_coeff_aeval_le_linear {x : ι → PowerSeries K} {A : ℝ}
    (hA : 0 ≤ A)
    (hx : ∀ i j, j ≤ n → v.abv (PowerSeries.coeff j (x i)) ≤ exp (A + B * j))
    {p : MvPolynomial ι ℤ} {h : ℝ}
    (hd : p.totalDegree ≤ d) (hp : ‖p‖ ≤ exp h) :
    v.abv (PowerSeries.coeff n (MvPolynomial.aeval x p)) ≤
      exp (v.arch (h + d + n) + (d * A + B * n)) := by
  simpa using (v.abv_coeff_aeval_le (b := fun _ => A) (B := B) (fun _ _ => hA)
    (fun _ _ i j hj => hx i j (hj.trans (Nat.div_le_self ..))) hd hp le_rfl)

end Emb

open Emb
variable [Field K]

/-- The joint coefficients through degree n (inclusive). -/
def jetCoeffs (n : ℕ) (x : ι → PowerSeries K) : ι × Fin (n+1) → K :=
  fun t => PowerSeries.coeff t.2 (x t.1)

lemma norm_map_coeff_aeval_le (σ : K →+* ℂ) {x : ι → PowerSeries K} {A B : ℝ} {d n : ℕ}
    (hA : 0 ≤ A)
    (hx : ∀ i j, j ≤ n → ‖σ (PowerSeries.coeff j (x i))‖ ≤ exp (A + B * j))
    {p : MvPolynomial ι ℤ} {h : ℝ}
    (hd : p.totalDegree ≤ d) (hp : ‖p‖ ≤ exp h) :
    ‖σ (PowerSeries.coeff n (MvPolynomial.aeval x p))‖ ≤
      exp (h + d + n + (d * A + B * n)) :=
  abv_coeff_aeval_le_linear ⟨none, σ⟩ hA hx hd hp

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {d n : ℕ} {h : ℝ}

/-- Applying integral polynomials of degree ≤ d with coefficient sum ≤ exp h. -/
theorem affineHeight_jetCoeffs_aeval [Finite ι] (n : ℕ) (x : ι → PowerSeries K)
    {p : κ → MvPolynomial ι ℤ}
    (hd : ∀ i, (p i).totalDegree ≤ d) (hh : 0 ≤ h) (hp : ∀ i, ‖p i‖ ≤ exp h) :
    affineHeight (jetCoeffs n (fun i => MvPolynomial.aeval x (p i))) ≤
      h + d + n + ∑ k ∈ range d, affineHeight (jetCoeffs (n / (k+1)) x) := by
  let b (k : ℕ) (v : Emb K) := v.logsAff (jetCoeffs (n / (k+1)) x)
  let a (v : Emb K) := v.arch (h + d + n)
  have hb (k : ℕ) (v : Emb K) : 0 ≤ b k v := v.logsAff_nonneg (Set.finite_range _)
  suffices affineHeight (jetCoeffs n (fun i => MvPolynomial.aeval x (p i))) ≤
      mean K (fun v => a v + ∑ k ∈ range d, b k v) by
    rwa [mean_add a, mean_sum _ b, mean_arch, sum_congr rfl
      (fun k _ => mean_logsAff (Set.finite_range _))] at this
  apply affineHeight_le'
  · exact (light_arch _).add (light_sum (fun k _ => light_logsAff (Set.finite_range _)))
  · intro v
    exact add_nonneg (v.arch_nonneg (by positivity)) (sum_nonneg fun k _ => hb k v)
  · rintro v ⟨i,m⟩
    rw [← add_zero (∑ k ∈ range d, b k v), ← zero_mul (m.val : ℝ)]
    refine v.abv_coeff_aeval_le (fun k _ => hb k v) ?_ (hd i) (hp i) (Nat.lt_succ_iff.mp m.2)
    intro k _ i j hj
    rw [zero_mul, add_zero]
    exact v.abv_le_exp_logsAff (Set.finite_range (jetCoeffs (n / (k+1)) x))
      (i, ⟨j, Nat.lt_succ_iff.mpr hj⟩)

/-- Input coefficient height growing linearly. -/
theorem affineHeight_jetCoeffs_aeval_linear [Finite ι] (n : ℕ)
    {x : ι → PowerSeries K} {A B : ℝ}
    (hB : 0 ≤ B) (hx : ∀ m ≤ n, affineHeight (jetCoeffs m x) ≤ A + B * m)
    {p : κ → MvPolynomial ι ℤ}
    (hd : ∀ i, (p i).totalDegree ≤ d) (hh : 0 ≤ h) (hp : ∀ i, ‖p i‖ ≤ exp h) :
    affineHeight (jetCoeffs n (fun i => MvPolynomial.aeval x (p i))) ≤
      h + d + n + (d * A + B * n * (1 + log d)) := by
  apply (affineHeight_jetCoeffs_aeval n x hd hh hp).trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ k ∈ range d, (A + B * n * ((k+1 : ℕ) : ℝ)⁻¹) := by
      refine sum_le_sum fun k _ => (hx _ (Nat.div_le_self ..)).trans (add_le_add le_rfl ?_)
      rw [mul_assoc, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le hB
    _ = d * A + B * n * harmonic d := by
      simp [sum_add_distrib, ← mul_sum, harmonic]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) (by positivity))

end OAI.NumberTheory.Transcendence.Arith
