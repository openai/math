module

public import OAI.NumberTheory.Transcendence.Curves.PeriodDefs
import OAI.NumberTheory.Transcendence.Curves.Algebra
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.IsIntegral

/-!
# Basic periods

We can feed the raw period definition data with coefficients over any
field embedded in the algebraic numbers. Complex conjugation preserves
the field; the multiplicative group gives all branches of logarithms.
-/

@[expose] public section
noncomputable section

open TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

lemma wordIntegral_map {α β : Type*} {f : α → β} {w : α → ℝ → ℂ} {w' : β → ℝ → ℂ}
    (h : ∀ a, w' (f a) = w a) (l : List α) :
    wordIntegral w' (l.map f) = wordIntegral w l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext t
    simp only [List.map_cons, wordIntegral, h, ih]

section BaseChange
variable {K : Type} [Field K] [Algebra k K] {ι : K →+* ℂ}

lemma PiecewiseSmooth.extendTensor {c : ℝ → Sol (ι.comp (algebraMap k K)) A}
    (h : PiecewiseSmooth c) : PiecewiseSmooth (fun s => (c s).extendTensor) := by
  obtain ⟨hc,n,t,h₀,h₁,h⟩ := h
  refine ⟨Sol.tensorHomeomorph.symm.continuous.comp_continuousOn hc, n,t,h₀,h₁,
    fun i hi => ⟨(h i hi).1, fun x => ?_⟩⟩
  induction x with
  | tmul a b =>
    simp only [Sol.extendTensor_tmul]
    exact contDiffOn_const.mul ((h i hi).2 b)
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy

end BaseChange

lemma periods_subset : periods ⊆ periodField :=
  IntermediateField.subset_adjoin _ _

lemma wordIntegral_mem_periods [SmoothCurve k A] {ι : k →+* ℂ}
    {c : ℝ → Sol ι A} (hc : PiecewiseSmooth c)
    (h₀ : ∀ f, c 0 f ∈ qbar) (h₁ : ∀ f, c 1 f ∈ qbar) (l : List (List (A × A))) :
    wordIntegral (pullCoeff c) l 1 ∈ periods := by
  have hι (x : k) : ι x ∈ qbar := by
    rw [← (c 0).commutes]
    exact h₀ _
  let := (ι.codRestrict qbar hι).toAlgebra
  change ℝ → Sol ((algebraMap qbar ℂ).comp (algebraMap k qbar)) A at c
  let c' (s) : Sol (algebraMap qbar ℂ) (qbar ⊗[k] A) := (c s).extendTensor
  have hmem (s) (hs : ∀ f, c s f ∈ qbar) (x) : c' s x ∈ qbar := by
    induction x with
    | tmul a b =>
      dsimp [c']
      rw [Sol.extendTensor_tmul]
      exact mul_mem a.property (hs b)
    | add x y hx hy =>
      rw [map_add]
      exact add_mem hx hy
  let f (a : A × A) := ((1 : qbar) ⊗ₜ[k] a.1, (1 : qbar) ⊗ₜ[k] a.2)
  refine ⟨_, inferInstance, inferInstance, inferInstance, c', ?_, hmem 0 h₀, hmem 1 h₁,
    l.map (List.map f), ?_⟩
  · exact PiecewiseSmooth.extendTensor (c := c) hc
  · rw [wordIntegral_map (w := pullCoeff c)]
    · rfl
    intro e
    funext s
    simp [pullCoeff, f, c', Function.comp_def]

lemma qbar_subset_periodField : ↑qbar ⊆ (periodField : Set ℂ) := fun z hz =>
  periodField.algebraMap_mem ⟨z,hz⟩

open scoped ComplexConjugate

lemma PiecewiseSmooth.conjugate {ι : k →+* ℂ} {c : ℝ → Sol ι A} (hc : PiecewiseSmooth c) :
    PiecewiseSmooth (fun s => (c s).map conj) := by
  obtain ⟨hc,n,t,h₀,h₁,h⟩ := hc
  refine ⟨?_, n,t,h₀,h₁,
    fun i hi => ⟨(h i hi).1, fun a => Complex.conjCLE.contDiff.comp_contDiffOn ((h i hi).2 a)⟩⟩
  exact Continuous.comp_continuousOn
    ((Sol.continuous_iff (fun p => p.map conj)).mpr fun a =>
      Complex.continuous_conj.comp (Sol.continuous_apply a)) hc

private lemma deriv_conj' (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun s => conj (f s)) x = conj (deriv f x) :=
  DFunLike.congr_fun (Complex.conjCLE.comp_fderiv (f := f) (x := x)) (1 : ℝ)

lemma wordIntegral_conjugate {ι : k →+* ℂ} (c : ℝ → Sol ι A) (l : List (List (A×A))) (s : ℝ) :
    wordIntegral (pullCoeff (fun t => (c t).map conj)) l s =
      conj (wordIntegral (pullCoeff c) l s) := by
  induction l generalizing s with
  | nil => simp [wordIntegral]
  | cons a l ih =>
    have hp (t) : pullCoeff (fun u => (c u).map conj) a t = conj (pullCoeff c a t) := by
      simp [pullCoeff, deriv_conj', map_list_sum, Function.comp_def]
    simp only [wordIntegral, hp, ih, ← map_mul, intervalIntegral, integral_conj, map_sub]

private lemma conj_mem {z : ℂ} (hz : z ∈ qbar) : conj z ∈ qbar :=
  mem_algebraicClosure_iff.mpr <|
    IsAlgebraic.algHom (Complex.conjAe.toAlgHom.restrictScalars ℚ)
      (mem_algebraicClosure_iff.mp hz)

lemma conjugate_mem_periods {z : ℂ} (hz : z ∈ periods) : conj z ∈ periods := by
  obtain ⟨A,_,_,_,c,hc,h₀,h₁,l,rfl⟩ := hz
  rw [← wordIntegral_conjugate]
  exact wordIntegral_mem_periods hc.conjugate (fun a => conj_mem (h₀ a))
    (fun a => conj_mem (h₁ a)) l

lemma conj_mem_periodField {z : ℂ} (hz : z ∈ periodField) : conj z ∈ periodField := by
  induction hz using IntermediateField.adjoin_induction with
  | mem _ hz => exact periods_subset (conjugate_mem_periods hz)
  | algebraMap x => exact qbar_subset_periodField (conj_mem x.property)
  | add _ _ _ _ ih jh => rw [map_add]; exact add_mem ih jh
  | inv _ _ ih => rw [map_inv₀]; exact inv_mem ih
  | mul _ _ _ _ ih jh => rw [map_mul]; exact mul_mem ih jh

lemma PiecewiseSmooth.of_contDiff {ι : k →+* ℂ} {c : ℝ → Sol ι A}
    (hc : ∀ f, ContDiff ℝ 1 (fun s => c s f)) : PiecewiseSmooth c :=
  ⟨((Sol.continuous_iff c).mpr fun _ => (hc _).continuous).continuousOn,
   1,(fun n => n), Nat.cast_zero, Nat.cast_one,
   fun _ _ => ⟨Nat.cast_lt.mpr (Nat.lt_succ_self _), fun f => (hc f).contDiffOn⟩⟩

open Polynomial in
/-- Every logarithm of a nonzero algebraic number is already one of the
generating periods. -/
lemma log_mem_periods {z : ℂ} (hz : Complex.exp z ∈ qbar) : z ∈ periods := by
  let E (t : ℝ) := Complex.exp (↑t * z)
  let L : Line qbar := ⟨X,X_ne_zero⟩
  let ι := algebraMap qbar ℂ
  let c (t : ℝ) := L.eval ι (E t) (by
    change IsUnit (eval₂ ι (E t) X)
    rw [eval₂_X]; exact (Complex.exp_ne_zero _).isUnit)
  have ct (t) : c t L.t = E t := L.eval_t ..
  have hform (a : L.R) : ∃ (n : ℕ) (p : Polynomial qbar),
      ∀ t, c t a = p.eval₂ ι (E t) * ((E t)⁻¹) ^ n := by
    have : IsLocalization.Away L.d L.R :=
      (show ∀ M : Line qbar, IsLocalization.Away M.d M.R from fun _ => inferInstance) L
    obtain ⟨n,p,h⟩ := IsLocalization.Away.surj L.d a
    change a * L.t ^ n = _ at h
    refine ⟨n,p,fun t => ?_⟩
    rw [← ct t, ← L.sol_poly, ← h, map_mul, map_pow, ct,
      inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)), mul_one]
  have hc : PiecewiseSmooth c := by
    refine .of_contDiff fun a => ?_
    obtain ⟨n,p,h⟩ := hform a
    simp only [h]
    have hE : ContDiff ℝ 1 E :=
      (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
    refine ContDiff.mul ?_ ?_
    · clear h
      induction p using Polynomial.induction_on' with
      | add _ _ ih jh => simp only [eval₂_add]; exact ih.add jh
      | monomial n _ => simp only [eval₂_monomial]; exact contDiff_const.mul (hE.pow n)
    · simp only [E, ← Complex.exp_neg]
      exact ((Complex.ofRealCLM.contDiff.mul contDiff_const).neg.cexp).pow n
  have he (t) (ht : E t ∈ qbar) (a) : c t a ∈ qbar := by
    obtain ⟨n,p,h⟩ := hform a
    rw [h]
    refine mul_mem ?_ (pow_mem (inv_mem ht) n)
    clear h
    induction p using Polynomial.induction_on' with
    | add _ _ ih jh => rw [eval₂_add]; exact add_mem ih jh
    | monomial n b => rw [eval₂_monomial]; exact mul_mem b.property (pow_mem ht n)
  have ht : IsUnit L.t := L.d_unit
  let a : L.R := ↑(ht.unit⁻¹)
  have a_mul : a * L.t = 1 := ht.unit.inv_mul
  have hp (s : ℝ) : pullCoeff c [(a,L.t)] s = z := by
    have hd : HasDerivAt E (E s * z) s := by
      have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 s := by
        simpa using! (Complex.ofRealCLM.hasDerivAt (x := s))
      simpa using (h.mul_const z).cexp
    simp only [pullCoeff, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ct]
    rw [hd.deriv, ← mul_assoc, ← ct, ← map_mul, a_mul, map_one, one_mul]
  refine ⟨_,inferInstance,inferInstance,inferInstance,c,hc,
    he 0 (by simp [E]), he 1 (by simpa [E]), [[(a,L.t)]], ?_⟩
  simp [wordIntegral,hp]

lemma log_mem_periodField {z : ℂ} (hz : Complex.exp z ∈ qbar) : z ∈ periodField :=
  periods_subset (log_mem_periods hz)

lemma pi_mem_periodField : (Real.pi : ℂ) ∈ periodField := by
  have hi : Complex.I ∈ qbar :=
    mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic
  rw [← mul_div_cancel_right₀ (Real.pi : ℂ) Complex.I_ne_zero]
  refine div_mem (log_mem_periodField ?_) (qbar_subset_periodField hi)
  rw [Complex.exp_pi_mul_I]
  exact neg_mem (one_mem _)

end OAI.NumberTheory.Transcendence.Curves
