module

public import OAI.NumberTheory.Langlands.UDual.CompactCasimir
public import OAI.LieTheory.Langlands.SmoothDefs
public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import OAI.NumberTheory.Langlands.TimeMode.Mode
import OAI.NumberTheory.Langlands.UDual.CasimirBasic
import OAI.GroupTheory.Langlands.LapRapid
import OAI.NumberTheory.Langlands.LieCompact
import OAI.NumberTheory.Langlands.LieAlg.LieProd
import OAI.NumberTheory.Langlands.URep.UDiffBasic
import OAI.LieTheory.Langlands.Deriv
import OAI.LieTheory.Langlands.JetBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Mode decay
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.TimeMode

open Analysis.Langlands GroupTheory.Langlands LieTheory.Langlands

open LieAlg TimeGroup _root_.MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  (p : TimeMode G)

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma smooth (v : p.Space) : Smooth (fun z ↦ p.act z v) :=
  fun z ↦ (p.urep.contDiff_act z v).of_le le_top

private lemma left {X : LieAlg (TimeGroup G)} {v w : p.Space}
    (h : HasDerivAt (fun t : ℝ ↦ p.act (exp (t • X)) v) w 0) :
    leftDeriv X (fun z ↦ p.act z v) = fun z ↦ p.act z w := by
  funext z
  refine ((((smooth p v).isCAt z).hasDerivAt (by simp) X).unique ?_)
  simp only [map_mul, Module.End.mul_apply]
  let L := (LinearMap.toContinuousLinearMap (p.act z)).restrictScalars ℝ
  exact L.hasFDerivAt.comp_hasDerivAt _ h

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (LieAlg G))

private def axes : Option ι → LieAlg (TimeGroup G)
  | none => (prodEquiv _ _).symm (equivReal.symm 1, 0)
  | some i => (prodEquiv _ _).symm (0, b i)

private lemma time (v : p.Space) :
    leftDeriv (axes b none) (fun z ↦ p.act z v) =
      fun z ↦ p.act z ((Complex.I * ↑(-p.2)) • v) := by
  apply left
  have he (t : ℝ) : exp (t • axes b none) = (.ofAdd t, 1) := by
    rw [exp_prod, axes, map_smul, LieEquiv.apply_symm_apply]
    simp [exp_real]
  simp only [he, act_apply, map_one, LinearMap.smul_apply, Module.End.one_apply]
  refine HasDerivAt.smul_const ?_ v
  simpa [timeChar_apply] using
    ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul (Complex.I * ↑(-p.2))).cexp

private lemma angular (v : p.Space) (i : ι) :
    leftDeriv (axes b (some i)) (fun z ↦ p.act z v) =
      fun z ↦ p.act z (p.1.diffAct (b i) v) := by
  apply left
  have he (t : ℝ) : exp (t • axes b (some i)) = (1, exp (t • b i)) := by
    rw [exp_prod, axes, map_smul, LieEquiv.apply_symm_apply]
    simp
  simp only [he, act_apply, map_one, one_smul]
  simpa using p.1.urep.hasDerivAt_act 1 (b i) v

private lemma eigen (v : p.Space) (z : TimeGroup G) :
    leftLap (axes b) (fun z ↦ p.act z v) z =
      (-(↑(p.1.casimir + p.2^2) : ℂ)) • p.act z v := by
  simp only [leftLap, Fintype.sum_option, time, angular]
  rw [← map_sum, p.1.sum_diffAct_sq, smul_smul, map_smul, map_smul, ← add_smul]
  congr 1
  push_cast
  linear_combination (p.2 : ℂ)^2 * Complex.I_sq

variable (G) in
public theorem exists_axes :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → LieAlg (TimeGroup G)),
    ∀ (p : TimeMode G) (y : p.Space), Smooth (fun z ↦ p.act z y) ∧
      ∀ z, ∑ i, leftDeriv (v i) (leftDeriv (v i) (fun z ↦ p.act z y)) z =
        (-(↑(p.1.casimir + p.2^2) : ℂ)) • p.act z y :=
  let e := stdOrthonormalBasis ℝ (LieAlg G)
  ⟨_, inferInstance, axes e, fun p y => ⟨smooth p y,eigen p e y⟩⟩

variable [MeasurableSpace G] [BorelSpace G]

public theorem rapid {s : Set (TimeGroup G)} (hs : IsCompact s) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : TimeGroup G → ℂ}, Smooth f → tsupport f ⊆ s →
      ∀ (p : TimeMode G) (v : p.Space),
        (1 + p.1.casimir + p.2^2)^n * ‖∫ z, f z • p.act z⁻¹ v ∂kappa G‖ ≤
          C * smoothNorm (2*n) f * ‖v‖ := by
  let e := stdOrthonormalBasis ℝ (LieAlg G)
  obtain ⟨C, hC, bd⟩ := rapid_of_leftLap (kappa G) (axes e) (hs.image continuous_inv) n
  obtain ⟨D, hD, inv⟩ := smoothNorm_comp_inv_le ℂ (2*n) hs
  refine ⟨C*D, by positivity, fun {f} hf ht p v ↦ ?_⟩
  rw [add_assoc, ← integral_inv_eq_self]
  simp only [inv_inv]
  have hsupp : tsupport (fun z ↦ f z⁻¹) ⊆ Inv.inv '' s :=
    closure_minimal (fun z hz ↦ ⟨z⁻¹, ht (subset_tsupport f hz), inv_inv z⟩)
      (hs.image continuous_inv).isClosed
  refine (bd (smooth p v) (fun z ↦ (p.urep.norm_act z v).le)
    (add_nonneg p.1.casimir_nonneg (sq_nonneg _)) (eigen p e v) hf.comp_inv hsupp).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (inv _ (hf.isC _) ht) hC

end OAI.NumberTheory.Langlands.TimeMode
