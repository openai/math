module

public import OAI.NumberTheory.Transcendence.Deep.Gauss.Laurent
public import OAI.NumberTheory.Transcendence.Deep.Gauss.PX
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Evaluation of Laurent series with coefficients tending to zero

For the completed Gauss field `K p`, evaluate term-by-term and
identify the sum with the abstract realization over a sufficiently
large complete Laurent-Gauss overfield.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open scoped LaurentSeries Polynomial PowerSeries
open HahnSeries Filter Topology

section General

variable {k : Type*} [Field k]

/-- Laurent series with coefficients tending to zero. -/
def LaurentDecay (v : AbsoluteValue k ℝ) (s : k⸨X⸩) : Prop :=
  Tendsto (fun i ↦ v (s.coeff i)) cofinite (𝓝 0)

variable {v : AbsoluteValue k ℝ} {s t : k⸨X⸩}


theorem LaurentDecay.tendsto (hs : LaurentDecay v s) :
    Tendsto (fun i ↦ v (s.coeff i)) cofinite (𝓝 0) := hs

theorem LaurentDecay.bounded (hs : LaurentDecay v s) : LaurentBounded v s :=
  laurentBounded_iff.mpr hs.tendsto.bddAbove_range_of_cofinite

theorem laurentDecay_iff_atTop :
    LaurentDecay v s ↔ Tendsto (fun i ↦ v (s.coeff i)) atTop (𝓝 0) := by
  rw [LaurentDecay, Int.cofinite_eq, tendsto_sup, and_iff_right]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_lt_atBot (order s)] with i hi
  rw [(LaurentSeries.hasOrder_order s).coeff_eq_zero hi, map_zero]

theorem laurentDecay_iff_nat :
    LaurentDecay v s ↔ Tendsto (fun i : ℕ ↦ v (s.coeff i)) atTop (𝓝 0) := by
  rw [laurentDecay_iff_atTop, ← Nat.map_cast_int_atTop, tendsto_map'_iff]
  rfl

theorem laurentDecay_coe_iff (s : k⟦X⟧) :
    LaurentDecay v (s : k⸨X⸩) ↔ Tendsto (fun i ↦ v (PowerSeries.coeff i s)) atTop (𝓝 0) := by
  simp only [laurentDecay_iff_nat, LaurentSeries.coeff_coe_powerSeries]

namespace LaurentDecay

variable (v)

theorem single (i : ℤ) (a : k) : LaurentDecay v (HahnSeries.single i a) := by
  rw [laurentDecay_iff_atTop]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with j hj
  simp [hj.ne']

theorem C (a : k) : LaurentDecay v (HahnSeries.C a) := single v 0 a

theorem algebraMap (a : k) : LaurentDecay v (algebraMap k k⸨X⸩ a) := C v a

theorem zero : LaurentDecay v 0 := by simpa using C v 0

theorem one : LaurentDecay v 1 := C v 1

theorem polynomial (f : k[X]) : LaurentDecay v (Algebra.algebraMap k[X] k⸨X⸩ f) := by
  apply (laurentDecay_coe_iff (f : k⟦X⟧)).mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop f.natDegree] with n hn
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hn, map_zero]

variable {v}

theorem neg (hs : LaurentDecay v s) : LaurentDecay v (-s) := by
  simpa [LaurentDecay] using hs

theorem add (hs : LaurentDecay v s) (ht : LaurentDecay v t) : LaurentDecay v (s + t) := by
  refine squeeze_zero (fun _ ↦ v.nonneg _) (fun i ↦ ?_)
    (by simpa using hs.tendsto.add ht.tendsto)
  rw [coeff_add]
  exact v.add_le _ _

theorem sub (hs : LaurentDecay v s) (ht : LaurentDecay v t) : LaurentDecay v (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

theorem mul (hs : LaurentDecay v s) (ht : LaurentDecay v t) (hv : IsNonarchimedean v) :
    LaurentDecay v (s * t) := by
  rw [laurentDecay_iff_atTop]
  refine tendsto_order.mpr ⟨fun ε h ↦ .of_forall fun i ↦ h.trans_le (v.nonneg _),
    fun ε hε ↦ ?_⟩
  have hs' := (laurentDecay_iff_atTop.mp hs).mul_const (laurentNorm v t)
  have ht' := (laurentDecay_iff_atTop.mp ht).const_mul (laurentNorm v s)
  rw [zero_mul] at hs'
  rw [mul_zero] at ht'
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hs'.eventually (ge_mem_nhds (half_pos hε)))
  obtain ⟨b, hb⟩ := eventually_atTop.mp (ht'.eventually (ge_mem_nhds (half_pos hε)))
  filter_upwards [eventually_ge_atTop (a + b)] with i hi
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [coeff_mul]
  refine Gauss.abs_sum_le hv _ _ (half_pos hε).le ?_
  intro j hj
  rw [map_mul]
  rcases le_or_gt a j.1 with hlo | hhi
  · exact (mul_le_mul_of_nonneg_left (ht.bounded.le _) (v.nonneg _)).trans (ha _ hlo)
  · have h := (Finset.mem_antidiagonal.mp hj).2.2
    exact (mul_le_mul_of_nonneg_right (hs.bounded.le _) (v.nonneg _)).trans (hb _ (by omega))

open LaurentSeries

theorem rescale (hs : LaurentDecay v s) (u : kˣ) (hu : v u ≤ 1) :
    LaurentDecay v (rescale u s) := by
  rw [laurentDecay_iff_nat]
  refine squeeze_zero (fun _ ↦ v.nonneg _) (fun n ↦ ?_) (laurentDecay_iff_nat.mp hs)
  rw [coeff_rescale, zpow_natCast, Units.val_pow_eq_pow_val, map_mul, map_pow]
  exact mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) hu)

end LaurentDecay

open LaurentSeries in
theorem LaurentBounded.rescale_decay (hs : LaurentBounded v s) (u : kˣ) (hu : v u < 1) :
    LaurentDecay v (LaurentSeries.rescale u s) := by
  rw [laurentDecay_iff_nat]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg _) hu).mul_const (laurentNorm v s)
  rw [zero_mul] at h
  refine squeeze_zero (fun _ ↦ v.nonneg _) (fun n ↦ ?_) h
  rw [coeff_rescale, zpow_natCast, Units.val_pow_eq_pow_val, map_mul, map_pow]
  exact mul_le_mul_of_nonneg_left (hs.le _) (pow_nonneg (v.nonneg _) _)

variable {Ω : Type*} [NormedField Ω] {σ : k⸨X⸩ →+* Ω}

theorem IsLaurentGauss.hasSum (hσ : IsLaurentGauss v σ) (hs : LaurentDecay v s) :
    HasSum (fun i ↦ σ (single i (s.coeff i))) (σ s) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h : {i | ¬ v (s.coeff i) ≤ ε / 2}.Finite := hs.tendsto (ge_mem_nhds (half_pos hε))
  apply (eventually_ge_atTop h.toFinset).mono
  intro t ht
  rw [dist_comm, dist_eq_norm, ← map_sum, ← map_sub]
  refine lt_of_le_of_lt (hσ.norm_le ?_) (half_lt_self hε)
  intro i
  simp only [coeff_sub, coeff_sum, coeff_single]
  by_cases hi : i ∈ t
  · rw [Finset.sum_eq_single_of_mem i hi, ite_eq_left rfl, sub_self, map_zero]
    · exact (half_pos hε).le
    · intro j _ hj; rw [ite_eq_right hj.symm]
  · rw [Finset.sum_eq_zero, sub_zero]
    · exact not_not.mp (fun hh ↦ hi (ht (h.mem_toFinset.mpr hh)))
    · intro j hj; rw [ite_eq_right (ne_of_mem_of_not_mem hj hi).symm]

end General

namespace Deep.PX

open Rat.AbsoluteValue
variable (p : ℕ) [Fact p.Prime]

/-- Laurent series with p-adically decaying coefficients. -/
abbrev Decays (s : ℚ⸨X⸩) := LaurentDecay (padic p) s

/-- Termwise evaluation at X in the completed Gauss field. -/
def eval (s : ℚ⸨X⸩) : K p := ∑' i, (s.coeff i : K p) * (Xk p) ^ i

variable {p} {s t : ℚ⸨X⸩}

theorem hasSum_eval (hs : Decays p s) :
    HasSum (fun i ↦ (s.coeff i : K p) * (Xk p) ^ i) (eval p s) := by
  apply Summable.hasSum
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_mul, norm_zpow, norm_Xk, one_zpow, mul_one, norm_rat, ← padic_apply]
  exact hs

theorem hasSum_eval_coe (s : ℚ⟦X⟧) (hs : Decays p s) :
    HasSum (fun n ↦ (↑(PowerSeries.coeff n s) : K p) * (Xk p) ^ n) (eval p s) := by
  have h := hasSum_eval hs
  rw [← Function.Injective.hasSum_iff (g := fun n : ℕ ↦ (n : ℤ)) Nat.cast_injective] at h
  · simpa [Function.comp_def, LaurentSeries.coeff_coe_powerSeries] using h
  · intro i hi
    have hn : i < 0 := lt_of_not_ge fun h ↦ hi ⟨i.toNat, Int.toNat_of_nonneg h⟩
    simp [PowerSeries.coeff_coe, hn]

section

variable {Ω : Type*} [NormedField Ω] {σ : ℚ⸨X⸩ →+* Ω}

/-- Compatibility of the two realizations on all decaying series. -/
theorem map_eval (hσ : IsLaurentGauss (padic p) σ) (φ : K p →+* Ω)
    (hφ : Continuous φ) (hx : φ (Xk p) = σ (single 1 1))
    (hs : Decays p s) : φ (eval p s) = σ s := by
  have hconst (a : ℚ) : φ a = σ (HahnSeries.C a) :=
    DFunLike.congr_fun (Subsingleton.elim (φ.comp (Rat.castHom _)) (σ.comp HahnSeries.C)) a
  apply ((hasSum_eval hs).map φ hφ).unique
  refine (hσ.hasSum hs).congr_fun (fun i ↦ ?_)
  rw [Function.comp_apply, map_mul, map_zpow₀, hx, hconst, ← map_zpow₀,
    ← RatFunc.single_zpow, ← map_mul, C_apply, single_mul_single, zero_add, mul_one]

theorem exists_emb_laurent [IsUltrametricDist Ω] [CompleteSpace Ω]
    (hσ : IsLaurentGauss (padic p) σ) :
    ∃ φ : K p →+* Ω, (∀ y, ‖φ y‖ = ‖y‖) ∧ φ (Xk p) = σ (single 1 1) := by
  obtain ⟨φ, hφ, _, hx⟩ := (isGauss_Xk p).exists_subst (dense_evalRat p) hσ.isGauss
    (fun a ↦ (hσ.norm_algebraMap a).trans ((padic_apply p a).trans (norm_rat p a).symm))
  exact ⟨φ, hφ, hx⟩

end

private theorem comparison (p : ℕ) [Fact p.Prime] :
    ∃ (Ω : Type) (_ : NormedField Ω) (σ : ℚ⸨X⸩ →+* Ω) (φ : K p →+* Ω),
      IsLaurentGauss (padic p) σ ∧ (∀ y, ‖φ y‖ = ‖y‖) ∧
      ∀ ⦃s⦄, Decays p s → φ (eval p s) = σ s := by
  obtain ⟨Ω, _, _, _, _, σ, hσ⟩ := Gauss.exists_laurent _ (padic_nonarch p)
  obtain ⟨φ, hφ, hx⟩ := exists_emb_laurent hσ
  exact ⟨Ω, inferInstance, σ, φ, hσ, hφ, fun _ ↦ map_eval hσ φ
    (AddMonoidHomClass.isometry_of_norm φ hφ).continuous hx⟩

theorem norm_eval (hs : Decays p s) : ‖eval p s‖ = laurentNorm (padic p) s := by
  obtain ⟨Ω, _, σ, φ, hσ, hφ, h⟩ := comparison p
  rw [← hφ, h hs, hσ hs.bounded]

theorem norm_eval_le_iff (hs : Decays p s) {R : ℝ} :
    ‖eval p s‖ ≤ R ↔ ∀ i, padic p (s.coeff i) ≤ R := by
  rw [norm_eval hs, hs.bounded.norm_le_iff]

theorem eval_inj (hs : Decays p s) (ht : Decays p t) :
    eval p s = eval p t ↔ s = t := by
  obtain ⟨Ω, _, σ, φ, _, _, h⟩ := comparison p
  rw [← (φ.injective).eq_iff, h hs, h ht, σ.injective.eq_iff]

theorem Decays.mul (hs : Decays p s) (ht : Decays p t) : Decays p (s * t) :=
  LaurentDecay.mul hs ht (padic_nonarch p)

theorem eval_add (hs : Decays p s) (ht : Decays p t) :
    eval p (s + t) = eval p s + eval p t := by
  obtain ⟨Ω, _, σ, φ, _, _, h⟩ := comparison p
  apply φ.injective
  rw [h (hs.add ht), map_add, map_add, h hs, h ht]

theorem eval_sub (hs : Decays p s) (ht : Decays p t) :
    eval p (s - t) = eval p s - eval p t := by
  obtain ⟨Ω, _, σ, φ, _, _, h⟩ := comparison p
  apply φ.injective
  rw [h (hs.sub ht), map_sub, map_sub, h hs, h ht]

theorem eval_mul (hs : Decays p s) (ht : Decays p t) :
    eval p (s * t) = eval p s * eval p t := by
  obtain ⟨Ω, _, σ, φ, _, _, h⟩ := comparison p
  apply φ.injective
  rw [h (hs.mul ht), map_mul, map_mul, h hs, h ht]

variable (p)

@[simp] theorem eval_single (i : ℤ) (a : ℚ) :
    eval p (single i a) = a * Xk p ^ i := by
  rw [eval, tsum_eq_single i]
  · simp
  · intro j hj
    simp [hj]

@[simp] theorem eval_C (a : ℚ) : eval p (HahnSeries.C a) = a := by
  rw [C_apply, eval_single, zpow_zero, mul_one]

@[simp] theorem eval_zero : eval p 0 = 0 := by simp [eval]

@[simp] theorem eval_one : eval p 1 = 1 := by simpa using eval_C p 1

/-- Laurent series with p-adically decaying coefficients. -/
def decaying : Subring ℚ⸨X⸩ where
  carrier := {s | Decays p s}
  add_mem' := LaurentDecay.add
  neg_mem' := LaurentDecay.neg
  mul_mem' := Decays.mul
  zero_mem' := LaurentDecay.zero _
  one_mem' := LaurentDecay.one _

theorem mem_decaying : s ∈ decaying p ↔ Decays p s := Iff.rfl

def evalHom : decaying p →+* K p where
  toFun s := eval p s
  map_add' s t := eval_add s.prop t.prop
  map_mul' s t := eval_mul s.prop t.prop
  map_zero' := eval_zero p
  map_one' := eval_one p

@[simp] theorem evalHom_apply (s : decaying p) : evalHom p s = eval p s := rfl

end Deep.PX
end OAI.NumberTheory.Transcendence
