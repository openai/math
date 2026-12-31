module

public import OAI.NumberTheory.Langlands.UDual.CasimirBasic
public import OAI.NumberTheory.Langlands.CasimirDual
import OAI.LieTheory.Langlands.Deriv
import OAI.NumberTheory.Langlands.URep.UDiffBasic
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.UDual.Schur
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Casimir comparison for P3 prop:uniform

The shared `UDual.casimir` uses one chosen invariant metric. Here we allow any
basis (e.g., orthonormal for *any* invariant metric) in the bound instead,
with any eigenvalue of the positive Laplacian for that basis. This covers
the Casimir specialization, and for P6 ze:uniform we also verify
the metric interpretation for invariant bases: a unique eigenvalue, which the
matrix coefficients exhibit. The calculation here follows `CasimirBasic`
and `CasimirDual`, varying the metric.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UDual

open LieTheory.Langlands

open scoped InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G]
    (ρ : UDual G) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (LieAlg G))

/-- Eigenvalue of the positive Laplacian on this irrep. -/
def Eigen (c : ℝ) : Prop :=
  ∃ v : ρ.Space, v ≠ 0 ∧
    -(∑ i, ρ.diffAct (b i) (ρ.diffAct (b i) v)) = (c : ℂ) • v

private theorem nontrivial_space : Nontrivial ρ.Space := by
  let : Nonempty (Fin ρ.dim) := ⟨⟨0, ρ.dim_pos⟩⟩
  infer_instance

variable [IsCompactLie G]

theorem eigen_casimir (e : OrthonormalBasis ι ℝ (LieAlg G)) :
    ρ.Eigen e.toBasis ρ.casimir := by
  let := nontrivial_space ρ
  obtain ⟨v,hv⟩ := exists_ne (0 : ρ.Space)
  exact ⟨v,hv, by simp [ρ.sum_diffAct_sq]⟩

private theorem energy_of_eigen (v : ρ.Space) (z : ℂ)
    (hv : -(∑ i, ρ.diffAct (b i) (ρ.diffAct (b i) v)) = z • v) :
    z * ↑(‖v‖ ^ 2) = ↑(∑ i, ‖ρ.diffAct (b i) v‖ ^ 2) := by
  have inner (w : ρ.Space) : ⟪w, w⟫_ℂ = ↑(‖w‖ ^ 2) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [← inner, ← inner_smul_right, ← hv, inner_neg_right, inner_sum,
    ← Finset.sum_neg_distrib, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← inner]
  exact (ρ.urep.inner_diffAct _ _ _).symm

theorem exists_eigen : ∃ c, ρ.Eigen b c := by
  let := nontrivial_space ρ
  let L : Module.End ℂ ρ.Space := -(∑ i, (ρ.diffAct (b i)).toLinearMap ^ 2)
  obtain ⟨z,hz⟩ := L.exists_eigenvalue
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  have h : -(∑ i, ρ.diffAct (b i) (ρ.diffAct (b i) v)) = z • v := by
    rw [← hv.apply_eq_smul]
    simp [L, sq]
  refine ⟨(∑ i, ‖ρ.diffAct (b i) v‖ ^ 2) / ‖v‖ ^ 2, v, hv.2, ?_⟩
  rw [Complex.ofReal_div, ← energy_of_eigen ρ b v z h,
    mul_div_cancel_right₀ _ (by have := hv.2; simp [this])]
  exact h

theorem casimir_le_of_eigen :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ρ : UDual G) (c : ℝ), ρ.Eigen b c → 0 ≤ c ∧ ρ.casimir ≤ A * c := by
  let e := stdOrthonormalBasis ℝ (LieAlg G)
  let r (X) := ∑ i, ‖b.repr X i‖ ^ 2
  refine ⟨∑ j, r (e j), Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  rintro ρ c ⟨v,hv,h⟩
  have en : c * ‖v‖ ^ 2 = ∑ i, ‖ρ.diffAct (b i) v‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, energy_of_eigen ρ b v _ h]
  have hp : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) _
  refine ⟨nonneg_of_mul_nonneg_left (by rw [en]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) hp, ?_⟩
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [mul_assoc, en, ← ρ.sum_norm_diffAct_sq e, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq ..)
  nth_rw 1 [← b.sum_repr (e j)]
  rw [map_sum, sum_apply]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [map_smul, smul_apply, norm_smul] using
    norm_sum_le Finset.univ (fun i => (ρ.diffAct (b.repr (e j) i • b i)) v)

open Real

theorem log_casimir_le_of_eigen :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ρ : UDual G) (c : ℝ), ρ.Eigen b c → ∀ T : ℝ,
      log (2 + ρ.casimir + |T|) ≤ B * log (2 + c + |T|) := by
  obtain ⟨A,hA,h⟩ := casimir_le_of_eigen b
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hx : 0 ≤ log (1 + A) := log_nonneg (by linarith)
  refine ⟨log (1 + A) / log 2 + 1, by positivity, fun ρ c hc T => ?_⟩
  obtain ⟨h0,hc'⟩ := h ρ c hc
  calc
    _ ≤ log ((1 + A) * (2 + c + |T|)) := by
      apply log_le_log (by have := ρ.casimir_nonneg; positivity)
      nlinarith [mul_nonneg hA (abs_nonneg T)]
    _ ≤ _ := by
      rw [log_mul (by positivity) (by positivity), add_mul, one_mul]
      have le : log 2 ≤ log (2 + c + |T|) :=
        log_le_log (by norm_num) (by linarith [abs_nonneg T])
      nth_rw 1 [← div_mul_cancel₀ (log (1 + A)) h2.ne']
      gcongr

open LieAlg

/-- Ad-invariance for the inner product for which this basis is orthonormal:
the Ad-matrices have their transpose as their inverse. -/
def invariantMetric : Prop :=
  ∀ g : G, ∀ i j, b.repr (Ad g⁻¹ (b i)) j = b.repr (Ad g (b j)) i

private theorem scalar (h : invariantMetric b) :
    ∃ z : ℂ, ∑ i, ρ.diff (b i) ^ 2 = z • 1 := by
  apply ρ.scalar_of_commute
  intro g
  have Ad_mul' (x) : ρ.diff (Ad g x) * ρ.ρ g = ρ.ρ g * ρ.diff x := by
    change ρ.urep.diff (Ad g x) * ρ.urep.ρ g = _
    rw [ρ.urep.diff_Ad, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  rw [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ j, (ρ.diff (b i) * ρ.ρ g) * ρ.diff (b.repr (Ad g⁻¹ (b i)) j • b j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, ← map_sum, b.sum_repr, mul_assoc, ← Ad_mul', Ad_inv,
        LieEquiv.apply_symm_apply, sq, mul_assoc]
    _ = ∑ j, ∑ i, (ρ.diff (b.repr (Ad g (b j)) i • b i) * ρ.ρ g) * ρ.diff (b j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        rw [h, map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, b.sum_repr, Ad_mul', sq, mul_assoc]

variable {ρ b} {c c' : ℝ}

theorem Eigen.act (hc : ρ.Eigen b c) (h : invariantMetric b) (v : ρ.Space) :
    (∑ i, ρ.diffAct (b i) (ρ.diffAct (b i) v)) = (-(c : ℂ)) • v := by
  obtain ⟨z,hz⟩ := scalar ρ b h
  have act (v : ρ.Space) : (∑ i, ρ.diffAct (b i) (ρ.diffAct (b i) v)) = z • v := by
    have t := congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) hz
    simp only [sq, map_sum, map_mul, map_smul, map_one] at t
    have u := congrArg (· v) t
    rw [sum_apply] at u
    exact u
  obtain ⟨w, hw, he⟩ := hc
  rw [neg_eq_iff_eq_neg, act, ← neg_smul] at he
  rw [act, smul_left_injective ℂ hw he]

theorem Eigen.unique (hc : ρ.Eigen b c) (hc' : ρ.Eigen b c') (h : invariantMetric b) :
    c = c' := by
  obtain ⟨v,hv,e⟩ := hc'
  rw [hc.act h, ← neg_smul, neg_neg] at e
  exact Complex.ofReal_injective (smul_left_injective ℂ hv e)

/-- In particular the eigenvalue on matrix coefficients. -/
theorem Eigen.coefficient (hc : ρ.Eigen b c) (h : invariantMetric b)
    (v : ρ.Space) (ℓ : ρ.Space →L[ℂ] ℂ) (g : G) :
    -leftLap b (fun x => ℓ (ρ.act x v)) g = (c : ℂ) * ℓ (ρ.act g v) := by
  have d (w : ρ.Space) (X : LieAlg G) :
      leftDeriv X (fun x => ρ.act x w) = fun x => ρ.act x (ρ.diffAct X w) := by
    funext x
    exact (((ρ.smooth_act w).isCAt x).hasDerivAt (by simp) X).unique
      (ρ.urep.hasDerivAt_act x X w)
  change -leftLap b (fun x => ℓ.restrictScalars ℝ (ρ.act x v)) g = _
  rw [leftLap_clm _ (ρ.smooth_act v)]
  simp only [leftLap, d]
  rw [← map_sum, hc.act h, map_smul]
  change -ℓ (_ • _) = _
  rw [map_smul, smul_eq_mul, neg_mul, neg_neg]

end OAI.NumberTheory.Langlands.UDual
