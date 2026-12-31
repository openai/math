module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vol.Setup
public import OAI.NumberTheory.Langlands.LatticeModifications.Vol.Algebra
public import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Integrating monomials over the simplex

As in vol:formula, by induction slicing at one coordinate. We keep arbitrary
radius and weights throughout; the beta integral in this form follows
directly by parts (also handles radius zero).
-/

public section

noncomputable section

open MeasureTheory Finset

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vol

lemma continuous_dp (a : ℕ) : Continuous (dp a : ℝ → ℝ) :=
  by unfold dp; fun_prop

private lemma derivative (a : ℕ) (x : ℝ) :
    HasDerivAt (dp (a+1)) (dp a x) x := by
  simp only [show dp (a+1) = (fun y : ℝ => y ^ (a+1) / _) from funext (dp_real _), dp_real]
  convert (hasDerivAt_pow (a+1) x).div_const ((a+1).factorial:ℝ) using 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
  have : ((a+1:ℕ) : ℝ) ≠ 0 := by positivity
  have : (a.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private lemma dp_convolution (a b : ℕ) (j w : ℝ) (hw : w ≠ 0) :
    ∫ x in (0:ℝ)..(j/w), dp b (j-w*x) * dp a x =
      dp (a+b+1) j * (w⁻¹) ^ (a+1) := by
  induction b generalizing a with
  | zero =>
    simp only [dp_zero, one_mul, Nat.add_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => derivative a x)
      ((continuous_dp a).intervalIntegrable _ _)]
    simp only [dp_real, div_eq_mul_inv, mul_pow, zero_pow (Nat.succ_ne_zero _)]
    ring
  | succ b ih =>
    have h (x : ℝ) : HasDerivAt (fun y => dp (b+1) (j-w*y))
        (-w * dp b (j-w*x)) x := by
      rw [mul_comm]
      have g : HasDerivAt (fun y => j-w*y) (-w) x := by
        simpa using (((hasDerivAt_id' x).const_mul w).const_sub j)
      exact (derivative b _).comp x g
    have c : Continuous (fun x => -w * dp b (j-w*x)) :=
      continuous_const.mul ((continuous_dp _).comp' (by fun_prop))
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ => h x) (fun x _ => derivative a x) (c.intervalIntegrable _ _)
      ((continuous_dp a).intervalIntegrable _ _)]
    have z (n : ℕ) : dp (n+1) (0:ℝ) = 0 := by simp [dp_real]
    simp only [mul_div_cancel₀ _ hw, sub_self, z, mul_zero, zero_mul, sub_zero, zero_sub,
      mul_assoc]
    rw [intervalIntegral.integral_const_mul, ih, show a+1+b = a+(b+1) by omega]
    rw [pow_succ _ (a+1)]
    field_simp

variable {ι : Type*} [Fintype ι] {w : ι → ℝ}

lemma isClosed_region (w : ι → ℝ) (j : ℝ) : IsClosed (region w j) :=
  isClosed_Ici.inter (isClosed_le (show Continuous (fun g : ι → ℝ => ∑ i, w i * g i) by fun_prop) (continuous_const (y := j)))

lemma region_le (hw : ∀ i, 0 < w i) {j : ℝ} {g : ι → ℝ}
    (h : g ∈ region w j) (i : ι) : g i ≤ j / w i :=
  (le_div_iff₀' (hw i)).mpr <|
    le_trans (single_le_sum (fun k _ => mul_nonneg (hw k).le (h.1 k)) (mem_univ i)) h.2

lemma isCompact_region (hw : ∀ i, 0 < w i) (j : ℝ) : IsCompact (region w j) :=
  (isCompact_Icc (a := 0) (b := fun i => j / w i)).of_isClosed_subset
    (isClosed_region w j) fun _ h => ⟨h.1, region_le hw h⟩

lemma continuous_monomial (b : ι → ℕ) :
    Continuous (fun g : ι → ℝ => ∏ i, dp (b i) (g i)) :=
  continuous_finsetProd _ fun i _ => (continuous_dp _).comp' (continuous_apply i)

private lemma slice {n : ℕ} {w : Fin (n+1) → ℝ} (hw : ∀ i, 0 < w i)
    (j : ℝ) (b : Fin (n+1) → ℕ) :
    (∫ g in region w j, ∏ i, dp (b i) (g i)) =
      ∫ x in Set.Icc 0 (j/w 0),
        (∫ y in region (fun i : Fin n => w i.succ) (j-w 0*x),
          ∏ i, dp (b i.succ) (y i)) * dp (b 0) x := by
  classical
  let I := Set.Icc 0 (j/w 0)
  let slice (x : ℝ) := region (fun i : Fin n => w i.succ) (j-w 0*x)
  let t : ℝ × (Fin n → ℝ) → ℝ := fun (x,y) => if x ∈ I then
    (slice x).indicator (fun y => ∏ i, dp (b i.succ) (y i)) y * dp (b 0) x else 0
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove _ _
  let f (g : Fin (n+1) → ℝ) := ∏ i, dp (b i) (g i)
  have E : (region w j).indicator f = t ∘ e := by
    funext g
    let y := fun i : Fin n => g i.succ
    have ee : e g = (g 0, y) := by
      change (g 0, fun i => g ((0 : Fin _).succAbove i)) = _
      rw [Fin.succAbove_zero]
    have iff : g ∈ region w j ↔ g 0 ∈ I ∧ y ∈ slice (g 0) := by
      constructor
      · intro h
        have h' := h.2
        rw [Fin.sum_univ_succ] at h'
        exact ⟨⟨h.1 _, region_le hw h _⟩, fun i => h.1 _, le_sub_iff_add_le'.mpr h'⟩
      · rintro ⟨hx,hy⟩
        refine ⟨Fin.cases hx.1 (fun i => hy.1 i), ?_⟩
        rw [Fin.sum_univ_succ]
        exact le_sub_iff_add_le'.mp hy.2
    rw [Function.comp_apply, ee]
    simp only [t, Set.indicator, iff, f, Fin.prod_univ_succ]
    rw [ite_and]
    split_ifs <;> first | exact mul_comm .. | rfl | rw [zero_mul]
  have ms := (isClosed_region w j).measurableSet
  have ht : Integrable t (volume.prod volume) := by
    rw [← he.integrable_comp_emb e.measurableEmbedding, ← E, integrable_indicator_iff ms]
    exact (continuous_monomial b).continuousOn.integrableOn_compact (isCompact_region hw _)
  rw [← integral_indicator ms, E, Function.comp_def, he.integral_comp', integral_prod _ ht,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ I
  · rw [Set.indicator_of_mem hx]
    simp only [t, ite_eq_left hx]
    rw [integral_mul_const, integral_indicator (isClosed_region _ _).measurableSet]
  · rw [Set.indicator_of_notMem hx]
    simp only [t, ite_eq_right hx, integral_zero]

private lemma integral_monomial_fin {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {j : ℝ} (hj : 0 ≤ j) (b : Fin n → ℕ) :
    (∫ g in region w j, ∏ i, dp (b i) (g i)) =
      dp (∑ i, (b i + 1)) j * ∏ i, (w i)⁻¹ ^ (b i + 1) := by
  induction n generalizing j with
  | zero =>
    have : region w j = Set.univ := Set.eq_univ_of_forall (fun _ =>
      ⟨fun i => Fin.elim0 i, by simpa⟩)
    simp [this, integral_const, volume_pi, measureReal_def]
  | succ n ih =>
    let d := ∑ i : Fin n, (b i.succ + 1)
    let c := ∏ i : Fin n, (w i.succ)⁻¹ ^ (b i.succ + 1)
    rw [slice hw]
    calc
      _ = ∫ x in Set.Icc 0 (j/w 0), (dp d (j-w 0*x) * dp (b 0) x) * c := by
        refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
        rw [ih (fun i => hw i.succ)
            (sub_nonneg.mpr ((le_div_iff₀' (hw 0)).mp hx.2)), mul_right_comm]
      _ = _ := by
        rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (div_nonneg hj (hw 0).le),
          dp_convolution _ _ _ _ (hw 0).ne', Fin.sum_univ_succ, Fin.prod_univ_succ,
          show b 0 + d + 1 = b 0 + 1 + d by omega, mul_assoc]

lemma integral_monomial (hw : ∀ i, 0 < w i)
    {j : ℝ} (hj : 0 ≤ j) (b : ι → ℕ) :
    (∫ g in region w j, ∏ i, dp (b i) (g i)) =
      dp (∑ i, (b i + 1)) j * ∏ i, (w i)⁻¹ ^ (b i + 1) := by
  classical
  let e := (Fintype.equivFin ι).symm
  let f := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e
  have hf : MeasurePreserving f := volume_measurePreserving_piCongrLeft _ _
  have fe (y) (i) : f y (e i) = y i := Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e y i
  rw [← e.sum_comp (fun i => b i + 1), ← e.prod_comp (fun i => (w i)⁻¹ ^ (b i + 1)),
    ← integral_monomial_fin (fun i => hw (e i)) hj,
    ← integral_indicator (isClosed_region w j).measurableSet,
    ← hf.integral_comp', ← integral_indicator (isClosed_region _ j).measurableSet]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have h : f y ∈ region w j ↔ y ∈ region (fun i => w (e i)) j := by
    change ((∀ i, 0 ≤ f y i) ∧ _ ≤ _) ↔ _
    rw [← e.forall_congr_right, ← e.sum_comp]
    simp only [fe]
    rfl
  simp only [Set.indicator]
  rw [← e.prod_comp]
  simp only [fe]
  exact if_congr h rfl rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Vol

end

/-!
# Simplex formula given the vanishing and push formulas for mixed intersections
-/

public section

noncomputable section

open Finset MeasureTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R] [Algebra ℝ R]

lemma integrand_eq (r : ℕ) (deg : R →ₗ[ℝ] ℝ) (H : R) (p : ι → R) (g : ι → ℝ) :
    integrand r deg H p g =
      ∑ q ∈ range (r+1), ∑ b ∈ (univ : Finset ι).piAntidiag q,
        (∏ i, dp (b i) (g i)) * deg (dp (r-q) H * ∏ i, p i ^ b i) := by
  rw [integrand, add_comm H, dp_add, map_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [dp_sum, sum_mul, map_sum]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [dp_smul, prod_smul, smul_mul_assoc, map_smul, smul_eq_mul]
  rw [mul_comm _ (dp _ H)]

omit [DecidableEq ι] in
lemma continuous_integrand (r : ℕ) (deg : R →ₗ[ℝ] ℝ) (H : R) (p : ι → R) :
    Continuous (integrand r deg H p) := by
  classical
  rw [funext (integrand_eq r deg H p)]
  exact continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun b _ =>
    (continuous_monomial b).mul continuous_const

lemma sum_shift {V : Type*} [AddCommMonoid V]
    (k : ι → ℕ) (d r : ℕ) (f : ℕ → (ι → ℕ) → V)
    (er : r = d + ∑ i, k i)
    (h : ∀ t b, t + (∑ i, b i) = r → (∃ i, b i < k i) → f t b = 0) :
    ∑ q ∈ range (r+1), ∑ b ∈ (univ : Finset ι).piAntidiag q, f (r-q) b =
      ∑ q ∈ range (d+1), ∑ a ∈ (univ : Finset ι).piAntidiag q, f (d-q) (k+a) := by
  let K := ∑ i, k i
  have hr : r = d+K := er
  rw [show r+1 = K+(d+1) by omega, sum_range_add,
    sum_eq_zero (s := range K), zero_add]
  · refine sum_congr rfl fun q hq => ?_
    replace hq := mem_range.mp hq
    rw [show r-(K+q) = d-q by omega]
    symm
    refine sum_bij_ne_zero (fun a _ _ => k+a) ?_ (fun _ _ _ _ _ _ => add_left_cancel)
      ?_ (fun _ _ _ => rfl)
    · intro a ha _
      exact mem_piAntidiag.mpr ⟨by simp [sum_add_distrib, (mem_piAntidiag.mp ha).1, K],
        fun i _ => mem_univ _⟩
    · intro b hb nz
      have sb := (mem_piAntidiag.mp hb).1
      have le : ∀ i, k i ≤ b i := by
        by_contra! hn; exact nz (h _ _ (by rw [sb]; omega) hn)
      let a i := b i - k i
      have e : k+a = b := funext fun i => Nat.add_sub_of_le (le i)
      rw [← e] at sb
      simp only [Pi.add_apply, sum_add_distrib] at sb
      exact ⟨a, mem_piAntidiag.mpr ⟨Nat.add_left_cancel sb, fun _ _ => mem_univ _⟩,
        by simpa only [e], e⟩
  · intro q hq
    replace hq := mem_range.mp hq
    refine sum_eq_zero fun b hb => h _ _ (by rw [(mem_piAntidiag.mp hb).1]; omega) ?_
    by_contra! hn
    exact not_le_of_gt hq ((sum_le_sum (fun i _ => hn i)).trans_eq (mem_piAntidiag.mp hb).1)

variable (n : ι → ℕ) (d : ℕ) (deg : R →ₗ[ℝ] ℝ) (H : R) (p : ι → R)
variable (m : ℕ → (ι → ℕ) → ℝ)
variable (small : ∀ t (b : ι → ℕ), t + (∑ i, b i) = dirDim n d →
  (∃ i, b i < n i - 1) → deg (dp t H * ∏ i, p i ^ b i) = 0)
variable (push : ∀ t a, t + (∑ i, a i) = d →
  deg (dp t H * ∏ i, p i ^ (n i - 1 + a i)) = m t a)

include small push

lemma integrand_eq' (g : ι → ℝ) :
    integrand (dirDim n d) deg H p g =
      ∑ q ∈ range (d+1), ∑ a ∈ (univ : Finset ι).piAntidiag q,
        (∏ i, dp (n i - 1 + a i) (g i)) * m (d-q) a := by
  rw [integrand_eq, sum_shift (fun i => n i - 1) d (dirDim n d)
    (fun t b => (∏ i, dp (b i) (g i)) * deg (dp t H * ∏ i, p i ^ b i)) rfl]
  · refine sum_congr rfl fun q hq => sum_congr rfl fun a ha => ?_
    simp only [Pi.add_apply]
    rw [push]
    rw [(mem_piAntidiag.mp ha).1]
    exact Nat.sub_add_cancel (Nat.lt_succ_iff.mp (mem_range.mp hq))
  · exact fun t b e h => by rw [small t b e h, mul_zero]

/-- Simplex formula, given vanishing for deficient powers and pushforward for
the remaining powers. -/
theorem contact_eq_expansion (hn : ∀ i, 0 < n i)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) {j : ℝ} (hj : 0 ≤ j) :
    contact (dirDim n d) deg H p w j = expansion n d w m j := by
  rw [contact, funext (integrand_eq' n d deg H p m small push), expansion,
    integral_finsetSum]
  · refine sum_congr rfl fun q _ => ?_
    rw [integral_finsetSum]
    · refine sum_congr rfl fun a ha => ?_
      rw [integral_mul_const, integral_monomial hw hj]
      have e i : n i - 1 + a i + 1 = n i + a i := by have := hn i; omega
      simp only [e, sum_add_distrib, (mem_piAntidiag.mp ha).1, smul_eq_mul]
    · exact fun a _ => ((continuous_monomial _).mul continuous_const).continuousOn
        |>.integrableOn_compact (isCompact_region hw _)
  · intro q _
    exact (continuous_finsetSum _ fun a _ =>
      (continuous_monomial _).mul continuous_const).continuousOn
        |>.integrableOn_compact (isCompact_region hw _)

end OAI.NumberTheory.Langlands.LatticeModifications.Vol

end

/-!
# Leading term of the contact expansion
-/

public section

noncomputable section

open Finset Polynomial

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma expansion_leading (n : ι → ℕ) (d : ℕ) (w : ι → ℝ)
    (m : ℕ → (ι → ℕ) → ℝ) :
    ∃ P : Polynomial ℝ, ∀ j, expansion n d w m j =
      dp (∑ i, n i) j * (∏ i, (w i)⁻¹ ^ n i) * m d 0 +
        j ^ ((∑ i, n i)+1) * P.eval j := by
  let M := ∑ i, n i
  refine ⟨∑ q ∈ range d, ∑ a ∈ (univ : Finset ι).piAntidiag (q+1),
    X^q * C ((↑(M+(q+1)).factorial)⁻¹ * (∏ i, (w i)⁻¹ ^ (n i + a i)) * m (d-(q+1)) a),
    fun j => ?_⟩
  rw [expansion, sum_range_succ', add_comm]
  congr 1
  · simp [smul_eq_mul]
  · rw [eval_finsetSum, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [eval_finsetSum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [dp_real, smul_eq_mul, eval_mul, eval_pow, eval_X, eval_C, ← mul_assoc, ← pow_add]
    rw [show M+1+q = M+(q+1) by omega]
    dsimp [M]
    ring

end OAI.NumberTheory.Langlands.LatticeModifications.Vol
