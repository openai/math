module

public import OAI.NumberTheory.Langlands.MatrixLieAlgebra
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.NumberTheory.Langlands.MatLie.Realization

/-!
# Lie exponential

We use a realization in matrices and the closed subgroup theorem
(`MatLie.LinEmb.flow_mlog`) to get an exponential chart.
-/

open Filter Topology
open scoped ContDiff

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LieAlg

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]

open MatLie
open scoped Analysis.Langlands.Frobenius

@[simp] lemma exp_zero : exp (0 : LieAlg G) = 1 := by
  let R := realization G
  apply R.embedding.injective
  rw [R.exp_eq, map_zero, NormedSpace.exp_zero, map_one]

lemma exp_add_of_commute {X Y : LieAlg G} (h : ⁅X, Y⁆ = 0) :
    exp (X + Y) = exp X * exp Y := by
  let R := realization G
  apply R.embedding.injective
  rw [R.exp_eq, map_mul, R.exp_eq, R.exp_eq, map_add,
    NormedSpace.exp_add_of_commute (R.commute_d h)]

@[simp] lemma exp_neg (X : LieAlg G) : exp (-X) = (exp X)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← exp_add_of_commute (by simp), neg_add_cancel, exp_zero]

lemma exp_add_smul (s t : ℝ) (X : LieAlg G) :
    exp ((s+t) • X) = exp (s • X) * exp (t • X) := by
  rw [add_smul, exp_add_of_commute (by simp)]

lemma exp_nsmul (n : ℕ) (X : LieAlg G) : exp (n • X) = exp X ^ n := by
  let R := realization G
  apply R.embedding.injective
  rw [map_pow, R.exp_eq, R.exp_eq, map_nsmul, NormedSpace.exp_nsmul]

lemma exp_zsmul (n : ℤ) (X : LieAlg G) : exp (n • X) = exp X ^ n := by
  cases n with
  | ofNat k => simpa using exp_nsmul k X
  | negSucc k =>
    rw [Int.negSucc_eq, ← Nat.cast_succ, neg_smul, natCast_zsmul, exp_neg, exp_nsmul,
      zpow_neg, zpow_natCast]

lemma continuous_exp : Continuous (exp (G := G)) := by
  let R := realization G
  apply R.embedding.isInducing.continuous_iff.mpr
  simp only [Function.comp_def, R.exp_eq]
  exact NormedSpace.exp_continuous.comp R.continuous_d

lemma tendsto_exp_zero : Tendsto exp (𝓝 (0 : LieAlg G)) (𝓝 1) := by
  simpa using continuous_exp.tendsto (0 : LieAlg G)

/-- One-parameter group. -/
@[expose] def expParam (x : LieAlg G) : Multiplicative ℝ →ₜ* G where
  toFun t := exp (t.toAdd • x)
  map_one' := by simp
  map_mul' t s := exp_add_smul t.toAdd s.toAdd x
  continuous_toFun := by
    have h : Continuous (Multiplicative.toAdd : Multiplicative ℝ → ℝ) := continuous_id
    exact continuous_exp.comp (h.smul continuous_const)

lemma eq_of_exp_smul {X Y : LieAlg G}
    (h : ∀ t : ℝ, exp (t • X) = exp (t • Y)) : X = Y := by
  let R := realization G
  apply R.inj
  exact curve_injective fun t ↦ by rw [← R.exp_eq_smul, ← R.exp_eq_smul, h]

lemma exists_exp_smul (f : Multiplicative ℝ →ₜ* G) :
    ∃ X : LieAlg G, ∀ t : ℝ, f (.ofAdd t) = exp (t • X) := by
  let R := realization G
  obtain ⟨y, hy⟩ := one_parameter
    ((show G →ₜ* R.toEmb.Mat from ⟨R.ρ, R.embedding.continuous⟩).comp f)
  obtain ⟨x, rfl⟩ := R.surj (x := y) (fun t ↦ ⟨_, hy t⟩)
  exact ⟨x, fun t ↦ R.embedding.injective ((hy t).trans (R.exp_eq_smul t x).symm)⟩

private lemma log_spec :
    Tendsto log (𝓝 (1 : G)) (𝓝 0) ∧
      (∀ᶠ g : G in 𝓝 1, exp (log g) = g) ∧ (∀ᶠ x : LieAlg G in 𝓝 0, log (exp x) = x) := by
  let R := realization G
  obtain ⟨P, e⟩ := R.exists_left
  have h : Tendsto R.ρ (𝓝 1) (𝓝 1) := by simpa using R.embedding.continuous.tendsto 1
  refine Classical.epsilon_spec (p := fun f : G → LieAlg G ↦ Tendsto f (𝓝 1) (𝓝 0) ∧
    (∀ᶠ g in 𝓝 1, exp (f g) = g) ∧ (∀ᶠ x in 𝓝 0, f (exp x) = x)) ?_
  refine ⟨P ∘ mlog ∘ R.ρ, ?_, ?_, ?_⟩
  · simpa using (P.continuous.tendsto 0).comp (tendsto_mlog.comp h)
  · filter_upwards [h.eventually R.toEmb.lin.flow_mlog, h.eventually eventually_exp_mlog]
      with g hg he
    obtain ⟨x, hx⟩ := R.surj (hg ⟨_, rfl⟩)
    apply R.embedding.injective
    simp only [Function.comp_apply]
    rw [R.exp_eq, ← hx, e, hx, he]
  · have hd : Tendsto R.d (𝓝 0) (𝓝 0) := by simpa using R.continuous_d.tendsto 0
    filter_upwards [hd.eventually eventually_mlog_exp] with x hx
    simp only [Function.comp_apply, R.exp_eq, hx, e]

lemma eventually_exp_log : ∀ᶠ g : G in 𝓝 1, exp (log g) = g :=
  log_spec.2.1

lemma eventually_log_exp : ∀ᶠ X : LieAlg G in 𝓝 0, log (exp X) = X :=
  log_spec.2.2

lemma tendsto_log : Tendsto log (𝓝 (1 : G)) (𝓝 0) := log_spec.1

@[simp] lemma log_one : log (1 : G) = 0 := by
  simpa using (eventually_log_exp (G := G)).self_of_nhds

lemma map_nhds_exp : Filter.map exp (𝓝 (0 : LieAlg G)) = 𝓝 1 := by
  apply le_antisymm tendsto_exp_zero
  calc
    _ = Filter.map (exp ∘ log) (𝓝 (1 : G)) :=
      ((Filter.map_congr (m₁ := exp ∘ log) (m₂ := id) eventually_exp_log).trans map_id).symm
    _ ≤ _ := by rw [← map_map]; exact map_mono tendsto_log

lemma map_nhds_log : Filter.map log (𝓝 (1 : G)) = 𝓝 0 := by
  rw [← map_nhds_exp, map_map,
    Filter.map_congr (m₁ := log ∘ exp) (m₂ := id) eventually_log_exp, map_id]

private lemma log_eq (R : Realizes G) (P : R.toEmb.Mat →L[ℝ] LieAlg G)
    (e : ∀ x, P (R.d x) = x) : log =ᶠ[𝓝 (1 : G)] P ∘ mlog ∘ R.ρ := by
  rw [← map_nhds_exp]
  apply eventually_map.mpr
  have h : Tendsto R.d (𝓝 0) (𝓝 0) := by simpa using R.continuous_d.tendsto 0
  filter_upwards [eventually_log_exp, h.eventually eventually_mlog_exp] with x hx hm
  simp [R.exp_eq, hx, hm, e]

lemma eventually_continuousAt_log : ∀ᶠ g : G in 𝓝 1, ContinuousAt log g := by
  let R := realization G
  obtain ⟨P, e⟩ := R.exists_left
  have h : Tendsto R.ρ (𝓝 1) (𝓝 1) := by simpa using R.embedding.continuous.tendsto 1
  filter_upwards [(log_eq R P e).eventually_nhds,
    h.eventually (contDiffAt_mlog.eventually (by simp))] with g hg hm
  exact (P.continuous.continuousAt.comp
    (hm.continuousAt.comp R.embedding.continuous.continuousAt)).congr (EventuallyEq.symm hg)

private lemma contDiffAt_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Realizes G) (f : E → G) (x : E) (hx : f x = 1)
    (hf : ContDiffAt ℝ ω (R.ρ ∘ f) x) :
    ContDiffAt ℝ ω (log ∘ f) x := by
  obtain ⟨P, e⟩ := R.exists_left
  have ht : Tendsto f (𝓝 x) (𝓝 1) := by
    rw [← hx, R.embedding.isInducing.tendsto_nhds_iff]
    exact hf.continuousAt
  have hm : ContDiffAt ℝ ω mlog ((R.ρ ∘ f) x) := by
    rw [Function.comp_apply, hx, map_one]
    exact contDiffAt_mlog
  exact (P.contDiff.contDiffAt.comp x (hm.comp x hf)).congr_of_eventuallyEq
    ((log_eq R P e).comp_tendsto ht)

lemma contDiffAt_bch :
    ContDiffAt ℝ ω (fun p : LieAlg G × LieAlg G ↦ log (exp p.1 * exp p.2)) 0 := by
  let R := realization G
  refine contDiffAt_log R (fun p : LieAlg G × LieAlg G ↦ exp p.1 * exp p.2) 0 (by simp) ?_
  simp only [Function.comp_def, map_mul, R.exp_eq]
  have hd := (contDiff_exp.comp R.D.contDiff)
  exact ((hd.comp contDiff_fst).mul (hd.comp contDiff_snd)).contDiffAt

lemma contDiffAt_bch_left (X : LieAlg G) :
    ContDiffAt ℝ ω (fun Y ↦ log ((exp X)⁻¹ * exp Y)) X := by
  let R := realization G
  refine contDiffAt_log R (fun y ↦ (exp X)⁻¹ * exp y) X (inv_mul_cancel _) ?_
  simp only [Function.comp_def, map_mul, R.exp_eq]
  exact (contDiff_const.mul (contDiff_exp.comp R.D.contDiff)).contDiffAt

open ContinuousLinearMap in
lemma hasFDerivAt_bch :
    HasFDerivAt (fun p : LieAlg G × LieAlg G ↦ log (exp p.1 * exp p.2))
      (ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _) 0 := by
  let R := realization G
  obtain ⟨P, e⟩ := R.exists_left
  let f (p : LieAlg G × LieAlg G) := exp p.1 * exp p.2
  have ht : Tendsto f (𝓝 0) (𝓝 1) := by
    rw [← show f 0 = 1 by simp [f]]
    exact ((continuous_exp.comp continuous_fst).mul (continuous_exp.comp continuous_snd)).tendsto _
  let L := R.D.comp (fst ℝ _ (LieAlg G)) + R.D.comp (snd ℝ (LieAlg G) _)
  have hd : HasFDerivAt (R.ρ ∘ f) L 0 := by
    simp only [Function.comp_def, f, map_mul, R.exp_eq]
    exact (hasStrictFDerivAt_prod_exp
      (R.D.comp (fst ℝ _ (LieAlg G))) (R.D.comp (snd ℝ (LieAlg G) _))).hasFDerivAt
  have hm : HasFDerivAt mlog (𝕜 := ℝ) 1 ((R.ρ ∘ f) 0) := by
    rw [show (R.ρ ∘ f) 0 = 1 by simp [f]]
    exact hasFDerivAt_mlog
  have hL : P.comp L = fst ℝ _ _ + snd ℝ _ _ := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    change P (R.d _ + R.d _) = _
    rw [map_add, e, e]; rfl
  rw [← hL]
  exact (P.hasFDerivAt.comp 0 (hm.comp 0 hd)).congr_of_eventuallyEq
    ((log_eq R P e).comp_tendsto ht)

end OAI.NumberTheory.Langlands.LieAlg
