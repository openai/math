module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.FlagOperators
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Analytic.Basic
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.BinomialMoments
import OAI.NumberTheory.Transcendence.Shared.MatOp
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Norm bounds for graded flag matrices

Estimate translation blocks by their grade gap. Estimate the cross blocks
using coefficientwise norms of the supplied polynomial lifts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

open Matrix MvPolynomial Metric

open scoped Matrix.Norms.Operator

variable (s : Shape)

lemma analyticAt_transMat (x : s.Q → ℂ) :
    AnalyticAt ℂ s.transMat x := by
  refine Matrix.analyticAt_op_iff.mpr fun i j => ?_
  let p := s.transMat (X : _ → MvPolynomial s.Q ℂ) i j
  have eq (z : s.Q → ℂ) : eval z p = s.transMat z i j := by
    simpa [Function.comp_def, p] using congr($(s.map_transMat (eval z) X) i j)
  simp_rw [← eq]
  exact AnalyticOnNhd.eval_mvPolynomial p x (Set.mem_univ _)

lemma grade_bound_transMat :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {H : ℝ}, 0 < H → ∀ {x : s.Q → ℂ}, ‖x‖ ≤ H →
      ∀ i j, ‖s.transMat x i j‖ ≤ K * H ^ (s.grade i - s.grade j) := by
  have hc : Continuous (s.transMat (A := ℂ)) :=
    continuous_iff_continuousAt.mpr fun x => (s.analyticAt_transMat x).continuousAt
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : s.Q → ℂ) 1).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨K, (norm_nonneg _).trans (hK 0 (by simp)), ?_⟩
  intro H hH x hx i j
  let z := (H : ℂ)⁻¹ • x
  have hz : ‖z‖ ≤ 1 := by simpa [z, norm_smul, abs_of_pos hH, inv_mul_le_iff₀ hH]
  have e : (H : ℂ) • z = x := smul_inv_smul₀ (by exact_mod_cast hH.ne') x
  rw [← e, transMat_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hH.le,
    mul_comm K]
  gcongr
  exact ((s.transMat z).entry_le_opNorm i j).trans (hK z (by simpa))

private lemma absorb (K : ℝ) : ∃ C : ℕ, ∀ H : ℝ, 2 ≤ H → K ≤ H ^ C := by
  obtain ⟨C,hC⟩ := pow_unbounded_of_one_lt K (show (1:ℝ) < 2 by norm_num)
  exact ⟨C, fun H hH => hC.le.trans (pow_le_pow_left₀ (by norm_num) hH _)⟩

lemma bound_transMat :
    ∃ C : ℕ, ∀ H : ℝ, 2 ≤ H → ∀ {x : s.Q → ℂ}, ‖x‖ ≤ H →
      ‖s.transMat x‖ ≤ H ^ C := by
  obtain ⟨K,hK,Hb⟩ := s.grade_bound_transMat
  obtain ⟨C,hC⟩ := absorb (Fintype.card s.Wire * K)
  refine ⟨C+s.R, ?_⟩
  intro H hH x hx
  have h1 : 1 ≤ H := by linarith
  rw [pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hC H hH) (by positivity))
  rw [mul_assoc]
  apply opNorm_le_card (by positivity)
  intro i j
  refine (Hb (by positivity) hx i j).trans ?_
  gcongr
  exact (Nat.sub_le ..).trans (s.grade_le _)

section
variable {A : Type*} [CommRing A]

/-- The cross-block map as endomorphism. -/
def crossMatrix : s.Lifts A →ₗ[A] Matrix s.Wire s.Wire A where
  toFun h := fromBlocks 0 (s.cross h) 0 0
  map_add' h k := by ext i j; cases i <;> cases j <;> simp
  map_smul' a h := by ext i j; cases i <;> cases j <;> simp

lemma shearMat_eq (h : s.Lifts A) : s.shearMat h = 1 + s.crossMatrix h := by
  ext i j
  cases i <;> cases j <;> simp [shearMat, crossMatrix, Matrix.one_apply]

lemma crossMatrix_mul_crossMatrix (h k : s.Lifts A) : s.crossMatrix h * s.crossMatrix k = 0 := by
  simp [crossMatrix, fromBlocks_multiply]

end

lemma bound_cross :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {δ : ℝ}, 0 ≤ δ → ∀ {h : s.Lifts ℂ},
      (∀ o i m, ‖(h o i).coeff m‖ ≤ δ) →
      ∀ i j, ‖s.cross h i j‖ ≤ K * δ := by
  let q (j b : s.Pin) : ℝ := j.val.choose b.val
  have hq j b : 0 ≤ q j b := Nat.cast_nonneg _
  have hsum j : 0 ≤ ∑ b, q j b := Finset.sum_nonneg fun _ _ => hq ..
  let K := max 1 (∑ j, ∑ b, q j b)
  have hK : 1 ≤ K := le_max_left ..
  refine ⟨K, zero_le_one.trans hK, ?_⟩
  intro δ hδ h hh i j
  rw [cross_apply]
  rcases j with j | j
  · exact (hh ..).trans (le_mul_of_one_le_left hδ hK)
  · have hK' : (∑ b, q j b) ≤ K :=
      (Finset.single_le_sum (fun j _ => hsum j) (Finset.mem_univ j)).trans (le_max_right ..)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hK' hδ)
    rw [spoke_inr, polyOp_apply]
    let f (b : s.Pin) := h i.1 (.inr b) * rename s.sel (hasse b.val (monomial j.val 1))
    change ‖(MvPolynomial.lcoeff ℂ i.2.val) (∑ b, f b)‖ ≤ _
    rw [map_sum, Finset.sum_mul]
    apply norm_sum_le_of_le
    intro b _
    change ‖AddMonoidAlgebra.coeff (f b) i.2.val‖ ≤ _
    dsimp only [f]
    rw [hasse_monomial, rename_monomial, coeff_mul_monomial']
    split
    · rw [norm_mul, mul_comm]
      gcongr
      · simp [q]
      · exact hh ..
    · rw [norm_zero]
      exact mul_nonneg (hq ..) hδ

lemma bound_crossMatrix :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {δ : ℝ}, 0 ≤ δ → ∀ {h : s.Lifts ℂ},
      (∀ o i m, ‖(h o i).coeff m‖ ≤ δ) →
      ‖s.crossMatrix h‖ ≤ K * δ := by
  obtain ⟨K,hK,h⟩ := s.bound_cross
  refine ⟨Fintype.card s.Wire * K, by positivity, ?_⟩
  intro δ hδ f hf
  rw [mul_assoc]
  apply opNorm_le_card (by positivity)
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · exact show ‖(0:ℂ)‖ ≤ _ by rw [norm_zero]; positivity
  · exact h hδ hf i j
  · exact show ‖(0:ℂ)‖ ≤ _ by rw [norm_zero]; positivity
  · exact show ‖(0:ℂ)‖ ≤ _ by rw [norm_zero]; positivity

lemma lip_model :
    ∃ C : ℕ, ∀ H : ℝ, 2 ≤ H → ∀ {δ : ℝ}, 0 ≤ δ →
      ∀ {x : s.Q → ℂ}, ‖x‖ ≤ H →
      ∀ {h k : s.Lifts ℂ}, (∀ o i m, dist ((h o i).coeff m) ((k o i).coeff m) ≤ δ) →
      ∀ i j, dist ((s.model x h).val i j) ((s.model x k).val i j) ≤ H ^ C * δ := by
  obtain ⟨K,hK,hf⟩ := s.bound_crossMatrix
  obtain ⟨D,hD⟩ := absorb K
  obtain ⟨E,hE⟩ := s.bound_transMat
  refine ⟨E+D, ?_⟩
  intro H hH δ hδ x hx h k hhk i j
  rw [dist_eq_norm, ← Matrix.sub_apply]
  refine (entry_le_opNorm ..).trans ?_
  rw [model, model, Units.val_mul, Units.val_mul, ← mul_sub, val_trans,
    val_shear, val_shear, shearMat_eq, shearMat_eq, add_sub_add_left_eq_sub,
    ← map_sub, neg_sub_neg, pow_add, mul_assoc]
  refine (norm_mul_le ..).trans ?_
  have hp : 0 ≤ H := by linarith
  apply mul_le_mul (hE H hH hx) _ (norm_nonneg _) (by positivity)
  refine le_trans (hf hδ ?_) (mul_le_mul_of_nonneg_right (hD H hH) hδ)
  intro o i m
  simpa only [Pi.sub_apply, coeff_sub, ← dist_eq_norm_sub, dist_comm] using hhk o i m

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {Q A : Type*} [SeminormedCommRing A]

lemma norm_dot_le (a : Q →₀ ℕ) {x : Q → A} {B : ℝ} (h : ∀ i, ‖x i‖ ≤ B) :
    ‖dot a x‖ ≤ a.degree * B := by
  rw [dot_sum_support, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  apply norm_sum_le_of_le
  intro i _
  rw [← nsmul_eq_mul]
  exact (norm_nsmul_le ..).trans (mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _))

lemma degree_le_card_mul [Fintype Q] {a : Q →₀ ℕ} {J : ℝ} (h : ∀ i, (a i : ℝ) ≤ J) :
    (a.degree : ℝ) ≤ Fintype.card Q * J := by
  have e : a.degree = ∑ i, a i := Finsupp.sum_fintype a (fun _ n => n) (by simp)
  rw [e, Nat.cast_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm
