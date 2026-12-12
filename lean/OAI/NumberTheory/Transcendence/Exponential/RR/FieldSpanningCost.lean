module

public import OAI.NumberTheory.Transcendence.Arith.Gauge.NF
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import OAI.NumberTheory.Transcendence.Arith.Geometry.Count
import OAI.NumberTheory.Transcendence.Arith.Geometry.HermiteProof
import OAI.NumberTheory.Transcendence.Arith.Local.Basic
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# Number field costs

## Cost of spanning a number field

Small root discriminant implies small integers spanning the field.
Indeed multiplication followed by a nonzero functional has full rank,
so has a perfect matching in a minima basis. Now multiply each pair
to see the functional cannot vanish on all products within the cost.
This file proves the resulting estimate for the
`Arith.Gauge.fieldLoss`. All estimates are existential.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.RR.K

open Arith GoN Metric MeasureTheory Real Module

namespace SpanCost

-- Variant of GoN.covol_estimate.
lemma prodMin_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {n} (hn : finrank ℝ E = n)
    (hμ : ∀ r : ℝ, 0 < r → r ^ n ≤ μ.real (closedBall 0 r)) :
    prodMin L n ≤ 8 ^ n * ZLattice.covolume L μ := by
  subst n
  let r := GoN.radius L (finrank ℝ E) + 1
  have hr : GoN.radius L (finrank ℝ E) < r := lt_add_one _
  have hp : 0 < profile L r := Finset.prod_pos (fun _ _ => by positivity)
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [profile_mul L rfl hr.le, ← mul_assoc, mul_comm _ (8 ^ _)]
  refine (hμ r ((radius_nonneg ..).trans_lt hr)).trans ?_
  refine (measure_compare L μ rfl (s := closedBall 0 r) (t := closedBall 0 (2*r))
    isBounded_closedBall (fun x hx y hy => (dist_triangle y x 0).trans (by
      rw [mem_closedBall] at hx hy; linarith))).1.trans
        (mul_le_mul_of_nonneg_right ?_ (ZLattice.covolume_pos L μ).le)
  refine (card_le L (2*r)).trans (le_trans ?_ (profile_scale L (by norm_num) le_rfl r))
  simp_rw [← mul_div_assoc, ← mul_assoc, show (2 : ℝ) * 2 * 2 = 8 by norm_num]
  exact le_rfl

open NumberField

open mixedEmbedding
open scoped NNReal Classical
variable (K : Type*) [Field K] [NumberField K]
local notation "n" => Module.finrank ℚ K
local notation "L" => mixedEmbedding.integerLattice K

lemma body_eq (r : ℝ≥0) (hr : 0 < (r : ℝ)) :
    convexBodyLT K (fun _ => r) = ball 0 (r : ℝ) := by
  rw [Prod.mk_zero_zero.symm, ← ball_prod_same, ball_pi _ hr, ball_pi _ hr]
  rfl

lemma vol (r : ℝ) (hr : 0 < r) :
    r ^ n ≤ volume.real (closedBall (0 : mixedSpace K) r) := by
  refine le_trans ?_ (measureReal_mono ball_subset_closedBall
    (isCompact_closedBall _ _).measure_lt_top.ne)
  have hb : convexBodyLT K (fun _ => ⟨r,hr.le⟩) = ball 0 r := body_eq K _ hr
  erw [measureReal_def, ← hb, convexBodyLT_volume,
    Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_pow]
  exact le_mul_of_one_le_left (by positivity) (one_le_convexBodyLTFactor K)

lemma touch (b : Basis (Fin n) ℚ K) (f : Dual ℚ K) (hf : f ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, f (b i * b (σ i)) ≠ 0 := by
  let M := Matrix.of fun j i => f (b i * b j)
  have det : M.det ≠ 0 := by
    intro h
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    let x := ∑ i, v i • b i
    have hx : x ≠ 0 := fun h => hv (funext (Fintype.linearIndependent_iff.mp b.linearIndependent v h))
    have vanish : f.comp (LinearMap.mulLeft ℚ x) = 0 := by
      refine b.ext fun j => ?_
      change f (x * b j) = 0
      dsimp only [x]
      rw [Finset.sum_mul, map_sum]
      refine Eq.trans ?_ (show M.mulVec v j = 0 from congrFun he j)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
      rfl
    apply hf
    ext y
    simpa [hx] using DFunLike.congr_fun vanish (x⁻¹ * y)
  rw [Matrix.det_apply'] at det
  obtain ⟨σ,-,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero det
  exact ⟨σ, fun i => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) i (Finset.mem_univ _)⟩

lemma basis :
    ∃ b : Basis (Fin n) ℚ K, (∀ i, IsIntegral ℤ (b i)) ∧
      (∀ i : Fin n, ∀ w : InfinitePlace K, w (b i) ≤ latticeMin L i) := by
  have : NeZero n := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨B,hB,h⟩ := (discreteCost_lattice L).exists_basis (mixedEmbedding.finrank K)
  have hl i : ∃ x : 𝓞 K, mixedEmbedding K x = B i := hB i
  choose x hx using hl
  let b := fun i => (x i : K)
  have hi : LinearIndependent ℚ b := by
    apply LinearIndependent.of_comp (mixedEmbedding K).toRatAlgHom.toLinearMap
    simpa only [← show ((mixedEmbedding K).toRatAlgHom.toLinearMap ∘ b) = B from funext hx]
      using B.linearIndependent.restrict_scalars' ℚ
  refine ⟨Basis.mk hi (hi.span_eq_top_of_card_eq_finrank (Fintype.card_fin _)).ge,
    fun i => ?_, fun i w => ?_⟩
  · rw [Basis.mk_apply]
    exact (x i).property
  · rw [Basis.mk_apply, latticeMin, ← h i]
    apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr
    refine ((convexBodyLT_mem K (fun _ => ⟨r,hr0.le⟩)).mp ?_ w).le
    rw [body_eq _ ⟨r,_⟩ hr0, mem_ball_zero_iff, show mixedEmbedding K (b i) = _ from hx i]
    exact hr

public lemma root_one_le : 1 ≤ rootDiscr K := by
  rw [rootDiscr_def]
  exact one_le_rpow (by exact_mod_cast Int.one_le_abs (discr_ne_zero K)) (by positivity)

lemma match_small (σ : Equiv.Perm (Fin n)) :
    ∃ i, latticeMin L (i : Fin n) * latticeMin L (σ i) ≤ 64 * rootDiscr K := by
  have : NeZero n := ⟨Module.finrank_pos.ne'⟩
  let m : Fin n → ℝ := fun i => latticeMin L i
  have bound : (∏ i, m i) ≤ 8 ^ n * √|discr K| := by
    unfold m
    rw [Fin.prod_univ_eq_prod_range]
    refine (prodMin_bound L volume (mixedEmbedding.finrank K) (vol K)).trans ?_
    rw [mixedEmbedding.covolume_integerLattice]
    gcongr
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  by_contra! h
  have lt : (∏ _ : Fin n, 64 * rootDiscr K) < ∏ i, m i * m (σ i) :=
    Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => by have := root_one_le K; positivity)
      (fun i _ => h i) Finset.univ_nonempty
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, rootDiscr_def,
    Int.cast_abs, rpow_inv_natCast_pow (abs_nonneg _) (NeZero.ne _), Finset.prod_mul_distrib,
    Equiv.prod_comp σ m, ← sq] at lt
  have hm i : 0 < m i := latticeMin_pos L (by rw [mixedEmbedding.finrank]; exact i.isLt)
  refine lt.not_ge ((pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => (hm i).le)) bound 2).trans ?_)
  rw [mul_pow, sq_sqrt (abs_nonneg _), pow_right_comm]
  norm_num

public lemma small_basis :
    ∃ b : Basis (Fin n) ℚ K, ∀ i, IsIntegral ℤ (b i) ∧
      ∀ w : InfinitePlace K, w (b i) ≤ 64 * rootDiscr K := by
  obtain ⟨b,hb,h⟩ := basis K
  let S := {x : K | IsIntegral ℤ x ∧ ∀ w : InfinitePlace K, w x ≤ 64 * rootDiscr K}
  have hs : ⊤ ≤ Submodule.span ℚ S := by
    refine (Submodule.dualAnnihilator_eq_bot_iff.mp (eq_bot_iff.mpr ?_)).ge
    intro f hf
    rw [Submodule.mem_bot]
    by_contra hne
    obtain ⟨σ,hσ⟩ := touch K b f hne
    obtain ⟨i,hi⟩ := match_small K σ
    refine hσ i ((Submodule.mem_dualAnnihilator _).mp hf _ (Submodule.subset_span
      ⟨(hb i).mul (hb (σ i)), fun w => ?_⟩))
    rw [map_mul]
    refine (mul_le_mul (h i w) (h _ w) (w.val.nonneg _) ((w.val.nonneg _).trans (h i w))).trans hi
  let B := Basis.ofSpan hs
  refine ⟨B.reindex (B.indexEquiv b), fun i => ?_⟩
  rw [Basis.reindex_apply]
  exact Basis.ofSpan_subset hs (Set.mem_range_self _)

public lemma spanLoss_le :
    Gauge.spanLoss K ≤ log n + log 64 + log (rootDiscr K) := by
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Module.finrank_pos
  have hr := root_one_le K
  have hp : 0 ≤ log n + log 64 + log (rootDiscr K) :=
    add_nonneg (add_nonneg (log_nonneg hn) (by positivity)) (log_nonneg hr)
  obtain ⟨b,h⟩ := small_basis K
  refine max_le hp (csInf_le ⟨0,fun _ hx => hx.1⟩ ⟨hp,b,fun i => (h i).1,fun w => ?_⟩)
  rw [exp_add, exp_add, exp_log (by positivity), exp_log (by positivity),
    exp_log (by positivity), mul_assoc]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).2 w

public lemma log_rootDiscr :
    log (rootDiscr K) = log (discr K) / n := by
  have hd := discr_ne_zero K
  rw [rootDiscr_def, Int.cast_abs, log_rpow (abs_pos.mpr (by exact_mod_cast hd)),
    log_abs, div_eq_inv_mul]

public lemma fieldLoss_le :
    Gauge.fieldLoss K ≤ 164 + log n + 2 * log (rootDiscr K) := by
  have hD : 0 ≤ log (discr K) := by
    rw [← log_abs]
    exact log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  rw [Gauge.fieldLoss, abs_of_nonneg hD, ← log_rootDiscr]
  linarith only [spanLoss_le K, log_le_sub_one_of_pos (show (0 : ℝ) < 64 by norm_num)]

end SpanCost
/-!
## Bounding the root discriminant

If all primes dividing the discriminant divide M, a power of M (exponent
logarithmic in the degree) clears the codifferent. We adapt the estimates
from `Arith.Geometry.HermiteProof`.
-/

open NumberField Local

variable {K : Type} [Field K] [NumberField K]

private abbrev codiff (K : Type) [Field K] [NumberField K] : FracIdeal K :=
  FractionalIdeal.dual ℤ ℚ 1

private lemma mem_diff (z : 𝓞 K) :
    z ∈ differentIdeal ℤ (𝓞 K) ↔
    ∀ w ∈ codiff K, IsIntegral ℤ ((z : K) * w) := by
  have h : z ∈ differentIdeal ℤ (𝓞 K) ↔
      (z : K) ∈ (differentIdeal ℤ (𝓞 K) : FracIdeal K) := by
    rw [FractionalIdeal.mem_coeIdeal]
    exact ⟨fun hz => ⟨z,hz,rfl⟩, fun ⟨z',hz,he⟩ => (show z' = z from Subtype.ext he) ▸ hz⟩
  rw [h, coeIdeal_differentIdeal ℤ ℚ,
    FractionalIdeal.mem_inv_iff (FractionalIdeal.dual_ne_zero ℤ ℚ
      (show (1 : FracIdeal K) ≠ 0 from one_ne_zero))]
  refine forall_congr' fun w => imp_congr_right fun _ => ?_
  rw [FractionalIdeal.mem_one_iff]
  exact ⟨fun ⟨y,h⟩ => h ▸ y.property, fun h => ⟨⟨_,h⟩,rfl⟩⟩

private lemma pow_mem_diff (M k : ℕ) (hk : finrank ℚ K < 2 ^ k)
    (hM : ∀ p : Nat.Primes, (p.val : ℤ) ∣ discr K → p.val ∣ M) :
    ((M ^ k : ℕ) : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K) := by
  rw [mem_diff]
  intro w hw
  rw [FinPlace.isIntegral_iff]
  intro v
  let p := v.resPrime
  rw [map_mul]
  by_cases he : (p.val : ℤ) ∣ discr K
  · let a : PPlace K p.val := ⟨v, rfl⟩
    rw [show v = a.val from rfl, ← a.norm_embedding, ← a.norm_embedding,
      show (((M ^ k : ℕ) : 𝓞 K) : K) = ((M ^ k : ℕ) : K)
        from map_natCast (algebraMap (𝓞 K) K) _, map_natCast]
    have hd := hk.trans_le (Nat.pow_le_pow_left p.property.two_le k)
    obtain ⟨z, hz⟩ := pow_dvd_pow_of_dvd (hM p he) k

    rw [hz, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_p p.val, inv_pow]
    have hp' : 0 < (p.val : ℝ)^k := by have := p.property.pos; positivity
    calc
      _ ≤ ((p.val : ℝ)^k)⁻¹ * 1 * (p.val : ℝ)^k := by
        gcongr
        · exact IsUltrametricDist.norm_natCast_le_one _ _
        · exact (Hermite.dual_small hw _ k a.embedding.toRatAlgHom hd).le
      _ = 1 := by rw [mul_one, inv_mul_cancel₀ hp'.ne']
  · have h := (mem_diff _).mp (discr_mem_differentIdeal K (𝓞 K)) w hw
    have h' := (FinPlace.isIntegral_iff _).mp h v
    have e := (v.abv_eq_one_iff _).mpr (mt (v.intCast_mem _).mp he)
    rw [map_mul, e, one_mul] at h'
    exact (mul_le_of_le_one_left (v.abv.nonneg _) (v.abv_le_one _)).trans h'

public lemma log_two_half : (1 : ℝ) / 2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (x := (2:ℝ)⁻¹) (by positivity)
  rw [log_inv] at h
  linarith

public lemma natLog_two {n : ℕ} (hn : 0 < n) : (Nat.log 2 n : ℝ) ≤ 2 * log n := by
  have h : (2:ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have h' := log_le_log (by positivity) h
  rw [log_pow] at h'
  linarith [mul_le_mul_of_nonneg_left log_two_half (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))]

public theorem root_bound {M : ℕ} (pos : 0 < M)
    (hM : ∀ p : Nat.Primes, (p.val : ℤ) ∣ discr K → p.val ∣ M) :
    log (rootDiscr K) ≤ (2 * log (finrank ℚ K) + 1) * log M := by
  have hd := Ideal.absNorm_dvd_norm_of_mem
    (pow_mem_diff M _ (Nat.lt_pow_succ_log_self (by decide) _) hM)
  rw [absNorm_differentIdeal K, Algebra.norm_natCast, NumberField.RingOfIntegers.rank,
    ← Nat.cast_pow, Int.natCast_dvd_natCast] at hd
  have h := Nat.le_of_dvd (by positivity) hd
  have l := log_le_log (by have := Int.natAbs_pos.mpr (discr_ne_zero K); positivity)
    (Nat.cast_le (α := ℝ) |>.mpr h)
  rw [Nat.cast_natAbs, Int.cast_abs, log_abs, Nat.cast_pow, Nat.cast_pow, log_pow,
    log_pow, Nat.cast_succ] at l
  rw [SpanCost.log_rootDiscr, div_le_iff₀' (by exact_mod_cast Module.finrank_pos)]
  refine l.trans ?_
  gcongr
  exact natLog_two Module.finrank_pos

end OAI.NumberTheory.Transcendence.Exponential.RR.K
