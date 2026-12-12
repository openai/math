module

public import OAI.NumberTheory.Transcendence.Shared.TateAlgebra
public import OAI.NumberTheory.Transcendence.Shared.JetMat
public import OAI.NumberTheory.Transcendence.MatrixApprox.Defs
import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Translating jets in the Tate algebra

Move a translation through jet multiplication. By taking longer input jets
than output jets, the error can be bounded exponentially in the jet length.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open PowerSeries MatrixApprox
open Real (exp)
open scoped Kronecker

namespace TateJet

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {r : ℝ} [hr : Fact (0 < r)]

omit hr in
lemma coeff_le {a s : ℝ} (hs : exp (-s) ≤ r)
    {f : Tate K r} (h : ‖f‖ ≤ exp a) (k : ℕ) :
    ‖coeff k (Tate.forget f)‖ ≤ exp (a + k*s) := by
  rw [← sub_neg_eq_add, Real.exp_sub, le_div_iff₀ (Real.exp_pos _), ← mul_neg,
    Real.exp_nat_mul]
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_nonneg _) hs k) (norm_nonneg _)) ((f.coeff_le k).trans h)

variable [CompleteSpace K]
variable {x : K}

lemma translateMat_eq (hx : ‖x‖ ≤ r) {m n : ℕ} (i : Fin m) (j : Fin n) :
    translateMat m n x i j = coeff i (Tate.forget (Tate.translate hx (Tate.var ^ j.val))) := by
  rw [translateMat, Matrix.of_apply, ← Polynomial.coeff_coe]
  simp [Polynomial.taylor_pow]

lemma coeff_translate_var_pow (hx : ‖x‖ ≤ r) (i j : ℕ) :
    coeff i (Tate.forget (Tate.translate hx (Tate.var ^ j))) =
      (j.choose i : K) * x ^ (j - i) :=
  (translateMat_eq hx (Fin.last i) (Fin.last j)).symm.trans (translateMat_apply ..)

lemma hasSum_translate (hx : ‖x‖ ≤ r) (f : Tate K r) (i : ℕ) :
    HasSum (fun j : ℕ => (j.choose i : K) * x ^ (j-i) * coeff j (Tate.forget f))
      (coeff i (Tate.forget (Tate.translate hx f))) := by
  have h := f.hasSum_power.map (Tate.translate hx) (Tate.continuous_translate hx)
  refine (h.map ((coeff i).comp Tate.forget.toLinearMap)
    (Tate.continuous_coeff i)).congr_fun (fun j => ?_)
  simp only [Function.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_smul]
  rw [coeff_translate_var_pow, smul_eq_mul, mul_comm]

variable {s t a : ℝ}

lemma error (hr' : exp (-s) ≤ r) (ht : 0 ≤ t) (hst : s ≤ t)
    (hx : ‖x‖ ≤ r) (hxt : ‖x‖ ≤ exp (-t))
    {f : Tate K r} (hf : ‖f‖ ≤ exp a)
    {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    ‖(∑ j : Fin n, translateMat m n x i j * coeff j (Tate.forget f)) -
      coeff i (Tate.forget (Tate.translate hx f))‖ ≤ exp (a + s*n - t*(n-m)) := by
  simp only [translateMat_apply]
  rw [norm_sub_rev, Fin.sum_univ_eq_sum_range (fun j => (j.choose i.val : K) *
    x^(j-i.val) * coeff j (Tate.forget f))]
  rw [← ((hasSum_nat_add_iff' n).mpr (hasSum_translate hx f i)).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le (fun j => ?_)
  rw [norm_mul, norm_mul, norm_pow]
  apply le_trans (mul_le_mul
    ((mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hxt _)) (coeff_le hr' hf _)
        (norm_nonneg _) (by positivity))
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_sub (by omega), Nat.cast_add]
  have : (i.val : ℝ) ≤ m := by exact_mod_cast i.isLt.le
  nlinarith

variable {α β : Type*} {F : Matrix α β (Tate K r)}

omit hr [CompleteSpace K] in
lemma small (hr' : exp (-s) ≤ r) (hs : 0 ≤ s) (hF : MatSmall a F) (m : ℕ) :
    MatSmall (a + m*s) (jetMat m (F.map Tate.forget)) := by
  intro i j
  rw [jetMat_apply]
  split
  · refine (coeff_le hr' (hF _ _) _).trans ?_
    apply Real.exp_le_exp.mpr
    gcongr
    omega
  · rw [norm_zero]
    exact Real.exp_nonneg _

/-- Move translation past jet multiplication. -/
lemma move [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hr' : exp (-s) ≤ r) (hr₁ : r ≤ 1) (hst : s ≤ t)
    (hx : ‖x‖ ≤ r) (hxt : ‖x‖ ≤ exp (-t)) (hF : MatSmall a F)
    {m n : ℕ} (hmn : m ≤ n) :
    MatSmall (a + s*n - t*(n-m))
      (((1 : Matrix α α K) ⊗ₖ translateMat m n x) * jetMat n (F.map Tate.forget) -
        jetMat m ((F.map (Tate.translate hx)).map Tate.forget) *
          ((1 : Matrix β β K) ⊗ₖ translateMat m n x)) := by
  rintro ⟨u,i⟩ ⟨v,j⟩
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp [ite_mul, mul_ite, Finset.sum_ite_irrel, jetMat_apply']
  have ht : 0 ≤ t := by
    simpa using (Real.exp_le_exp.mpr (neg_le_neg hst)).trans (hr'.trans hr₁)
  have hf : ‖F u v * Tate.var ^ j.val‖ ≤ exp a := (norm_mul_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ((norm_pow_le ..).trans
      (by rw [Tate.norm_var]; exact pow_le_one₀ hr.out.le hr₁))).trans (hF u v))
  have h := error hr' ht hst hx hxt hf hmn i
  rw [map_mul (Tate.translate hx), map_mul, map_mul, coeff_mul_jet m] at h
  simpa only [translateMat_eq hx, map_pow, Tate.forget_var] using h

end TateJet
end OAI.NumberTheory.Transcendence
