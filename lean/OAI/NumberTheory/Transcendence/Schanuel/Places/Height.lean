module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.ProductFormula
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean

/-! # Targets for evaluation, and scalar height -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

namespace FinitePlace

/-- ℂ equipped with the (nonarchimedean) norm. -/
def Ω (_ : FinitePlace) := ℂ

instance (v : FinitePlace) : NontriviallyNormedField v.Ω where
  __ := v.abv.toNormedField
  non_trivial := v.nontriv

instance (v : FinitePlace) : IsAlgClosed v.Ω := inferInstanceAs (IsAlgClosed ℂ)
instance (v : FinitePlace) : CharZero v.Ω := inferInstanceAs (CharZero ℂ)

instance (v : FinitePlace) : IsUltrametricDist v.Ω where
  dist_triangle_max x y z := by
    simp only [dist_eq_norm_sub]
    rw [← sub_add_sub_cancel x y z]
    exact v.nonarch ..

end FinitePlace

namespace Place

abbrev Ω : Place → Type
  | .arch _ => ℂ
  | .fin v => v.Ω

instance : (v : Place) → NontriviallyNormedField v.Ω
  | .arch _ => inferInstanceAs (NontriviallyNormedField ℂ)
  | .fin v => inferInstanceAs (NontriviallyNormedField v.Ω)

instance (v : Place) : IsAlgClosed v.Ω := by cases v <;> infer_instance
instance (v : Place) : CharZero v.Ω := by cases v <;> infer_instance

instance (v : FinitePlace) : IsUltrametricDist (fin v).Ω := inferInstanceAs (IsUltrametricDist v.Ω)

def hom : (v : Place) → ℂ →+* v.Ω
  | .arch σ => σ.toAlgHom.toRingHom
  | .fin _ => RingHom.id _

lemma hom_arch (σ : Arch) (x : ℂ) : (arch σ).hom x = σ x := rfl
@[simp] lemma norm_hom (v : Place) (x : ℂ) : ‖v.hom x‖ = v.abv x := by cases v <;> rfl

variable (v : Place)

lemma sum_le {ι : Type*} {s : Finset ι} {f : ι → ℂ} {r : ℝ}
    (h : ∀ i ∈ s, v.abv (f i) ≤ Real.exp r) :
    v.abv (∑ i ∈ s, f i) ≤ Real.exp (v.a * Real.log s.card + r) := by
  rcases s.eq_empty_or_nonempty with (rfl | hs)
  · simpa only [Finset.sum_empty, map_zero] using Real.exp_nonneg _
  cases v with
  | arch σ =>
    rw [a_arch, one_mul, Real.exp_add, abv_arch, map_sum]
    refine (norm_sum_le ..).trans ?_
    exact (Finset.sum_le_card_nsmul _ _ _ h).trans <| by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Real.le_exp_log _) (Real.exp_nonneg _)
  | fin v =>
    rw [a_fin, zero_mul, zero_add]
    exact (v.nonarch.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

lemma int_le (n : ℤ) : v.abv n ≤ Real.exp (v.a * Real.log |(n : ℝ)|) := by
  cases v with
  | arch σ => simpa using Real.le_exp_log |(n : ℝ)|
  | fin v =>
    rw [a_fin, zero_mul, Real.exp_zero]
    exact v.nonarch.apply_intCast_le_one (by simp) (map_one _) v.abv.map_neg

lemma mul_le {x y : ℂ} {r s : ℝ} (hx : v.abv x ≤ Real.exp r) (hy : v.abv y ≤ Real.exp s) :
    v.abv (x*y) ≤ Real.exp (r+s) := by
  rw [map_mul, Real.exp_add]
  exact mul_le_mul hx hy (v.abv.nonneg _) (Real.exp_nonneg _)

lemma add_le {x y : ℂ} {r : ℝ} (hx : v.abv x ≤ Real.exp r) (hy : v.abv y ≤ Real.exp r) :
    v.abv (x+y) ≤ Real.exp (v.a * Real.log 2 + r) := by
  let f (b : Bool) := if b then x else y
  have h := v.sum_le (s := Finset.univ) (f := f) (r := r)
    (fun b _ => by cases b; exact hy; exact hx)
  simpa [f, add_comm y x] using h

lemma max_log_le {x : ℂ} {r : ℝ} (hr : 0 ≤ r) (hx : v.abv x ≤ Real.exp r) :
    max (v.log x) 0 ≤ r := by
  by_cases h : x = 0
  · simpa [h]
  · exact max_le ((v.abv_le_exp_iff h r).mp hx) hr

lemma le_exp_max_log (x : ℂ) : v.abv x ≤ Real.exp (max (v.log x) 0) :=
  (v.abv_le_exp_log x).trans (Real.exp_le_exp.mpr (le_max_left _ _))

end Place

namespace Law

variable (μ : Law)

lemma h_le {r : Place → ℝ} {x : ℂ} (hr : Light r) (hn : ∀ v, 0 ≤ r v)
    (hx : ∀ v : Place, v.abv x ≤ Real.exp (r v)) : μ.h x ≤ μ.mean r :=
  μ.mono (.max (.log x) .zero) hr (fun v => v.max_log_le (hn v) (hx v))

@[simp] lemma h_zero : μ.h 0 = 0 := by simp [h, mean_zero]
@[simp] lemma h_one : μ.h 1 = 0 := by simp [h, mean_zero]
@[simp] lemma h_neg (x : ℂ) : μ.h (-x) = μ.h x := by simp [h]

@[simp] lemma h_inv (x : ℂ) : μ.h x⁻¹ = μ.h x := by
  have e (v : Place) : max (v.log x⁻¹) 0 = max (v.log x) 0 - v.log x := by
    rw [Place.log_inv, ← max_sub_sub_right, sub_self, zero_sub, max_comm]
  simp only [h, e, mean_sub, mean_log, sub_zero]

lemma h_mul (x y : ℂ) : μ.h (x*y) ≤ μ.h x + μ.h y := by
  unfold h
  rw [← mean_add]
  exact μ.h_le (.add (.max (.log x) .zero) (.max (.log y) .zero))
    (fun _ => add_nonneg (le_max_right ..) (le_max_right ..))
    (fun v => v.mul_le (v.le_exp_max_log x) (v.le_exp_max_log y))

lemma h_div (x y : ℂ) : μ.h (x/y) ≤ μ.h x + μ.h y := by
  simpa [div_eq_mul_inv] using μ.h_mul x y⁻¹

lemma h_add (x y : ℂ) : μ.h (x+y) ≤ Real.log 2 + (μ.h x + μ.h y) := by
  let r (v : Place) := v.a * Real.log 2 + (max (v.log x) 0 + max (v.log y) 0)
  have hr : Light r :=
    .add (.mul_const .a _) (.add (.max (.log x) .zero) (.max (.log y) .zero))
  have hn (v) : 0 ≤ r v :=
    add_nonneg (mul_nonneg v.a_nonneg (Real.log_nonneg (by norm_num)))
      (add_nonneg (le_max_right ..) (le_max_right ..))
  have hx (v : Place) : v.abv (x+y) ≤ Real.exp (r v) :=
    v.add_le
      ((v.le_exp_max_log _).trans
        (Real.exp_le_exp.mpr (le_add_of_nonneg_right (le_max_right ..))))
      ((v.le_exp_max_log _).trans
        (Real.exp_le_exp.mpr (le_add_of_nonneg_left (le_max_right ..))))
  simpa [r, h, mean_add, mean_mul_const] using μ.h_le hr hn hx

@[simp] lemma h_pow (x : ℂ) (n : ℕ) : μ.h (x^n) = n * μ.h x := by
  unfold h
  rw [← mean_const_mul]
  congr 1
  funext v
  rw [Place.log_pow, mul_max_of_nonneg _ _ (Nat.cast_nonneg n), mul_zero]

end Law
end OAI.NumberTheory.Transcendence.Schanuel.Places
