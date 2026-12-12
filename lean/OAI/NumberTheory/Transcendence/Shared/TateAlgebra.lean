module

public import Mathlib.RingTheory.PowerSeries.Restricted
public import Mathlib.RingTheory.PowerSeries.GaussNorm
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Restricted power series with Gauss norm

`PowerSeries.Tate K r` over a nonarchimedean normed field, radius
`r : ℝ` strictly positive. Coe into power series. Complete for
complete K. Evaluation on a Banach K-algebra (including translation
by a scalar). Derivative and restriction.
-/

@[expose] public section
noncomputable section
open Filter
open scoped Topology

namespace PowerSeries

variable (K : Type*) [NormedField K] [IsUltrametricDist K]

/-- The embedded algebra of restricted power series. -/
def restrictedSubalgebra (r : ℝ) : Subalgebra K (PowerSeries K) where
  carrier := {f | IsRestricted r f}
  add_mem' := PowerSeries.isRestricted.add r
  mul_mem' := PowerSeries.isRestricted.mul r
  algebraMap_mem' := PowerSeries.isRestricted_C r

def Tate (r : ℝ) : Type _ := restrictedSubalgebra K r
deriving CommRing, Algebra K

namespace Tate

variable {K} {r : ℝ}

def forget : Tate K r →ₐ[K] PowerSeries K := (restrictedSubalgebra K r).val

instance : CoeOut (Tate K r) (PowerSeries K) := ⟨forget⟩

lemma forget_injective : Function.Injective (forget (K := K) (r := r)) :=
  Subtype.val_injective

@[ext] lemma ext {f g : Tate K r}
    (h : ∀ i : ℕ, coeff i (forget f) = coeff i (forget g)) : f = g :=
  forget_injective (PowerSeries.ext h)

lemma restricted (f : Tate K r) : IsRestricted r (forget f) := f.2

@[simp]
lemma forget_algebraMap (a : K) : forget (algebraMap K (Tate K r) a) = C a := rfl

/-- The indeterminate. -/
def var : Tate K r :=
  ⟨X, by
    rw [show (X : K⟦X⟧) = monomial 1 1 by ext; rw [coeff_monomial, coeff_X]]
    exact PowerSeries.isRestricted_monomial r 1 1⟩

@[simp] lemma forget_var : forget (var : Tate K r) = X := rfl

instance : Norm (Tate K r) where
  norm f := gaussNorm norm r (forget f)

lemma norm_eq (f : Tate K r) :
    ‖f‖ = ⨆ i : ℕ, ‖coeff i (forget f)‖ * r ^ i :=
  gaussNorm_eq norm r _

lemma hasGaussNorm (f : Tate K r) : HasGaussNorm norm r (forget f) :=
  ((PowerSeries.isRestricted_iff' r _).mp f.restricted).bddAbove_range

lemma coeff_le (f : Tate K r) (i : ℕ) :
    ‖coeff i (forget f)‖ * r ^ i ≤ ‖f‖ :=
  le_gaussNorm norm r _ f.hasGaussNorm i

lemma norm_le_iff {f : Tate K r} {a : ℝ} :
    ‖f‖ ≤ a ↔ ∀ i : ℕ, ‖coeff i (forget f)‖ * r ^ i ≤ a :=
  norm_eq f ▸ ciSup_le_iff f.hasGaussNorm

variable [hr : Fact (0 < r)]

lemma norm_add_le_max (f g : Tate K r) :
    ‖f + g‖ ≤ max ‖f‖ ‖g‖ :=
  gaussNorm_add_le_max norm r (forget f) (forget g) hr.out.le norm_nonneg
    IsUltrametricDist.norm_add_le_max f.hasGaussNorm g.hasGaussNorm

lemma normedSpaceCore : NormedSpace.Core K (Tate K r) where
  norm_nonneg f := gaussNorm_nonneg norm r (forget f) norm_nonneg
  norm_smul c f := by
    rw [norm_eq, norm_eq, Real.mul_iSup_of_nonneg (norm_nonneg _)]
    simp only [map_smul, norm_smul, mul_assoc]
  norm_triangle f g := by
    have h (f : Tate K r) : 0 ≤ ‖f‖ := gaussNorm_nonneg norm r (forget f) norm_nonneg
    exact (norm_add_le_max f g).trans <|
      max_le (le_add_of_nonneg_right (h g)) (le_add_of_nonneg_left (h f))
  norm_eq_zero_iff f :=
    (gaussNorm_eq_zero_iff norm r (forget f) norm_zero norm_nonneg
      (fun _ => norm_eq_zero.mp) hr.out f.hasGaussNorm).trans (map_eq_zero_iff _ forget_injective)

instance : NormedAddCommGroup (Tate K r) := .ofCore normedSpaceCore

instance : IsUltrametricDist (Tate K r) :=
  .isUltrametricDist_of_isNonarchimedean_norm norm_add_le_max

instance : NormedCommRing (Tate K r) where
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le f g := by
    refine norm_le_iff.mpr fun i => ?_
    rw [map_mul, coeff_mul]
    obtain ⟨⟨a,b⟩,h,hmax⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.antidiagonal i)
      (fun x => coeff x.1 (forget f) * coeff x.2 (forget g))
    obtain rfl : a + b = i := Finset.mem_antidiagonal.mp (h ⟨(i,0), by simp⟩)
    exact (mul_le_mul_of_nonneg_right hmax (pow_nonneg hr.out.le _)).trans <| by
      rw [pow_add, norm_mul, mul_mul_mul_comm]
      exact mul_le_mul (f.coeff_le _) (g.coeff_le _) (by have := hr.out; positivity) (norm_nonneg _)

instance : NormedAlgebra K (Tate K r) where
  norm_smul_le c f := (normedSpaceCore.norm_smul c f).le

@[simp] lemma norm_var : ‖(var : Tate K r)‖ = r := by
  refine le_antisymm (norm_le_iff.mpr fun i => ?_) ?_
  · rw [forget_var, coeff_X]
    split
    · subst i; simp
    · simpa using hr.out.le
  · simpa [coeff_X] using (var : Tate K r).coeff_le 1

instance : NormOneClass (Tate K r) where
  norm_one := by
    refine le_antisymm (norm_le_iff.mpr fun i => ?_) ?_
    · rw [map_one, coeff_one]
      split
      · subst i; simp
      · simp
    · simpa using (1 : Tate K r).coeff_le 0

lemma lipschitzWith_coeff (i : ℕ) :
    LipschitzWith ((r ^ i)⁻¹).toNNReal (fun f : Tate K r => coeff i (forget f)) := by
  have hr' : 0 < r ^ i := pow_pos hr.out _
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hr'.le), ← div_eq_inv_mul,
    le_div_iff₀ hr', dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
  exact coeff_le _ _

lemma continuous_coeff (i : ℕ) :
    Continuous (fun f : Tate K r => coeff i (forget f)) :=
  (lipschitzWith_coeff i).continuous

instance [CompleteSpace K] : CompleteSpace (Tate K r) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose a ha using fun i => cauchySeq_tendsto_of_complete
    ((lipschitzWith_coeff i).uniformContinuous.comp_cauchySeq hu)
  have h (ε : ℝ) (he : 0 < ε) :
      ∃ N, ∀ n ≥ N, ∀ i, ‖coeff i (forget (u n)) - a i‖ * r ^ i ≤ ε := by
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu ε he
    refine ⟨N, fun n hn i => le_of_tendsto
      (((ha i).const_sub _).norm.mul_const _) ?_⟩
    refine (eventually_ge_atTop N).mono fun m hm => ?_
    simpa using (norm_le_iff (f := u n - u m) (a := ε)).mp (by rw [← dist_eq_norm]; exact (hN n hn m hm).le) i
  have hf : IsRestricted r (mk a) := by
    rw [PowerSeries.isRestricted_iff']
    refine Metric.tendsto_atTop.mpr fun ε he => ?_
    obtain ⟨N,hN⟩ := h (ε/3) (by positivity)
    obtain ⟨I,hI⟩ := Metric.tendsto_atTop.mp
      ((PowerSeries.isRestricted_iff' r _).mp (restricted (u N))) (ε / 3) (by positivity)
    refine ⟨I, fun i hi => ?_⟩
    have hb := (le_abs_self _).trans_lt (by simpa only [dist_zero_right, Real.norm_eq_abs] using hI i hi)
    rw [coeff_mk, dist_zero_right, Real.norm_of_nonneg (by have := hr.out; positivity)]
    have h₁ := mul_le_mul_of_nonneg_right
      (norm_sub_le (coeff i (forget (u N))) (coeff i (forget (u N)) - a i))
      (pow_nonneg hr.out.le i)
    rw [sub_sub_cancel, add_mul] at h₁
    linarith [hN N le_rfl i]
  refine ⟨⟨_,hf⟩, Metric.tendsto_atTop.mpr fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := h _ (half_pos he)
  refine ⟨N, fun n hn => ?_⟩
  erw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_le_iff.mpr fun i => ?_) (half_lt_self he)
  erw [map_sub]
  change ‖coeff i (forget (u n)) - coeff i (mk a)‖ * r ^ i ≤ ε / 2
  rw [coeff_mk]
  exact hN n hn i

lemma hasSum_power (f : Tate K r) :
    HasSum (fun i => coeff i (forget f) • var ^ i) f := by
  refine Metric.tendsto_atTop.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp
    ((PowerSeries.isRestricted_iff' r _).mp f.restricted) _ (half_pos he)
  refine ⟨Finset.range N, fun s hs => ?_⟩
  rw [dist_eq_norm']
  refine lt_of_le_of_lt (norm_le_iff.mpr fun i => ?_) (half_lt_self he)
  simp [coeff_X_pow]
  split
  next => simp [(half_pos he).le]
  next hi =>
    rw [sub_zero]
    have h := hN i (not_lt.mp fun h => hi (hs (Finset.mem_range.mpr h)))
    exact (le_abs_self _).trans (by simpa only [dist_zero_right, Real.norm_eq_abs] using h.le)

@[elab_as_elim]
lemma induction {p : Tate K r → Prop}
    (closed : IsClosed {f | p f})
    (power : ∀ (a : K) (n : ℕ), p (a • var ^ n))
    (add : ∀ f g, p f → p g → p (f + g))
    (f : Tate K r) : p f := by
  refine closed.mem_of_tendsto f.hasSum_power (Eventually.of_forall fun s => ?_)
  exact Finset.sum_induction _ _ add (by simpa using power 0 0) (fun i _ => power _ i)

section evaluation

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra K A]
  [IsUltrametricDist A] [CompleteSpace A] {x : A} (hx : ‖x‖ ≤ r)

include hx

omit hr in
lemma summable (f : Tate K r) : Summable fun i => coeff i (forget f) • x ^ i := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (fun i => ?_) ((PowerSeries.isRestricted_iff' r _).mp f.restricted)
  rw [norm_smul]
  gcongr
  exact (norm_pow_le x i).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)

def evalLin : Tate K r →ₗ[K] A where
  toFun f := ∑' i, coeff i (forget f) • x ^ i
  map_add' f g := by
    simp only [map_add, add_smul]
    exact (summable hx f).tsum_add (summable hx g)
  map_smul' c f := by
    simp only [map_smul, smul_assoc, RingHom.id_apply]
    exact ((summable hx f).hasSum.const_smul c).tsum_eq

lemma evalLin_le (f : Tate K r) : ‖evalLin hx f‖ ≤ ‖f‖ := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => le_trans ?_ (f.coeff_le i)
  rw [norm_smul]
  gcongr
  exact (norm_pow_le x i).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)

lemma evalLin_continuous : Continuous (evalLin hx : Tate K r → A) := by
  refine ((evalLin hx).mkContinuous 1 ?_).continuous
  simpa using evalLin_le hx (K := K)

lemma evalLin_pow (i : ℕ) : evalLin (K := K) hx (var ^ i) = x ^ i := by
  simp [evalLin, coeff_X_pow]

def eval : Tate K r →ₐ[K] A :=
  .ofLinearMap (evalLin hx)
    (by simpa using evalLin_pow (K := K) hx 0)
    (by
      intro f g
      have := evalLin_continuous (K := K) hx
      induction f using induction with
      | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | add _ _ i j => rw [add_mul, map_add, map_add, add_mul, i, j]
      | power a i =>
        induction g using induction with
        | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
        | add _ _ i j => rw [mul_add, map_add, map_add, mul_add, i, j]
        | power b j =>
          rw [smul_mul_smul_comm, ← pow_add, map_smul, map_smul, map_smul,
            smul_mul_smul_comm, evalLin_pow, evalLin_pow, evalLin_pow, pow_add])

@[simp]
lemma eval_var : eval (K := K) hx var = x := by
  simpa [eval] using evalLin_pow (K := K) hx 1

lemma norm_eval_le (f : Tate K r) : ‖eval hx f‖ ≤ ‖f‖ := evalLin_le hx f

@[fun_prop]
lemma continuous_eval : Continuous (eval (K := K) hx) := evalLin_continuous hx

lemma hasSum_eval (f : Tate K r) :
    HasSum (fun i => coeff i (forget f) • x ^ i) (eval hx f) :=
  (summable hx f).hasSum

end evaluation

lemma hom_ext {A : Type*} [NormedRing A] [NormedAlgebra K A]
    (f g : Tate K r →ₐ[K] A) (hf : Continuous f) (hg : Continuous g)
    (h : f var = g var) :
    f = g := by
  refine AlgHom.ext fun p => ?_
  induction p using induction with
  | closed => exact isClosed_eq hf hg
  | power _ _ => simp [h]
  | add _ _ i j => rw [map_add, map_add, i, j]

section translate
variable [CompleteSpace K]

def translate {a : K} (ha : ‖a‖ ≤ r) : Tate K r →ₐ[K] Tate K r :=
  eval (x := var + algebraMap K _ a) ((norm_add_le_max ..).trans (by simp [ha]))

@[simp] lemma translate_var {a : K} (ha : ‖a‖ ≤ r) :
    translate ha var = var + algebraMap K _ a := eval_var _

lemma norm_translate_le {a : K} (ha : ‖a‖ ≤ r) (f : Tate K r) :
    ‖translate ha f‖ ≤ ‖f‖ := norm_eval_le _ _

@[fun_prop]
lemma continuous_translate {a : K} (ha : ‖a‖ ≤ r) : Continuous (translate ha) :=
  continuous_eval _

@[simp]
lemma translate_zero (f : Tate K r) :
    translate (a := 0) (by simpa using hr.out.le) f = f := by
  have h0 : ‖(0:K)‖ ≤ r := by simpa using hr.out.le
  exact DFunLike.congr_fun (hom_ext (translate h0) (AlgHom.id K _) (continuous_translate h0)
    continuous_id (by simp)) f

lemma translate_translate {a b : K} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (f : Tate K r) :
    translate hb (translate ha f) = translate (a := a+b)
      ((IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)) f := by
  have hab : ‖a+b‖ ≤ r := (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)
  refine DFunLike.congr_fun (hom_ext ((translate hb).comp (translate ha)) (translate hab)
    ((continuous_translate hb).comp (continuous_translate ha)) (continuous_translate hab) ?_) f
  simp [add_comm, add_left_comm]

lemma eval_translate {a b : K} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (f : Tate K r) :
    eval hb (translate ha f) = eval (x := a+b)
      ((IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)) f := by
  have hab : ‖a+b‖ ≤ r := (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)
  refine DFunLike.congr_fun (hom_ext ((eval hb).comp (translate ha)) (eval hab)
    ((continuous_eval hb).comp (continuous_translate ha)) (continuous_eval hab) ?_) f
  simp [add_comm]

@[simp]
lemma eval_zero_arg (f : Tate K r) :
    eval (x := (0:K)) (by simpa using hr.out.le) f = constantCoeff (forget f) := by
  rw [← (hasSum_eval _ _).tsum_eq, tsum_eq_single 0]
  · simp
  intro b hb
  simp [hb]

@[simp]
lemma constantCoeff_translate {a : K} (ha : ‖a‖ ≤ r) (f : Tate K r) :
    constantCoeff (forget (translate ha f)) = eval ha f := by
  rw [← eval_zero_arg, eval_translate]
  simp

end translate

section restrict

variable {s : ℝ} [hs : Fact (0 < s)]

def restrict (h : s ≤ r) : Tate K r →ₐ[K] Tate K s where
  toFun f := ⟨forget f, (PowerSeries.isRestricted_iff' s _).mpr
    (squeeze_zero (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hs.out.le _))
      (fun _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.out.le h _) (norm_nonneg _))
      ((PowerSeries.isRestricted_iff' r _).mp f.restricted))⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

omit hr in
@[simp]
lemma forget_restrict (h : s ≤ r) (f : Tate K r) : forget (restrict h f) = forget f := rfl

omit hr in
lemma norm_restrict_le (h : s ≤ r) (f : Tate K r) : ‖restrict h f‖ ≤ ‖f‖ := by
  rw [norm_le_iff]
  intro i
  rw [forget_restrict]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.out.le h _) (norm_nonneg _)).trans
    (coeff_le f i)

@[fun_prop]
lemma continuous_restrict (h : s ≤ r) : Continuous (restrict h : Tate K r → _) := by
  refine ((restrict h (K := K)).toLinearMap.mkContinuous 1 ?_).continuous
  intro f
  simpa using norm_restrict_le h f

lemma eval_restrict [CompleteSpace K] (h : s ≤ r) {a : K} (ha : ‖a‖ ≤ s)
    (f : Tate K r) : eval ha (restrict h f) = eval (ha.trans h) f :=
  (hasSum_eval ha (restrict h f)).unique (hasSum_eval (ha.trans h) f)

end restrict

lemma coeff_derivative_le (f : Tate K r) (i : ℕ) :
    ‖coeff i ((PowerSeries.derivative (R := K)) (forget f))‖ * r ^ i ≤
      r⁻¹ * (‖coeff (i+1) (forget f)‖ * r ^ (i+1)) := by
  rw [coeff_derivative, ← Nat.cast_add_one, norm_mul, ← div_eq_inv_mul,
    pow_succ, ← mul_assoc _ _ r, mul_div_cancel_right₀ _ hr.out.ne']
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))
    (pow_nonneg hr.out.le _)

def derivation : Derivation K (Tate K r) (Tate K r) where
  toFun f := ⟨PowerSeries.derivative (forget f), by
    apply (PowerSeries.isRestricted_iff' r _).mpr
    refine squeeze_zero (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.out.le _))
      f.coeff_derivative_le ?_
    simpa using (((PowerSeries.isRestricted_iff' r _).mp f.restricted).comp
      (tendsto_add_atTop_nat 1)).const_mul r⁻¹⟩
  map_add' f g := forget_injective (map_add (PowerSeries.derivative (R := K)) (forget f) (forget g))
  map_smul' c f := forget_injective (map_smul (PowerSeries.derivative (R := K)).toLinearMap c (forget f))
  map_one_eq_zero' := forget_injective ((PowerSeries.derivative (R := K)).map_one_eq_zero)
  leibniz' f g := forget_injective ((PowerSeries.derivative (R := K)).leibniz (forget f) (forget g))

@[simp] lemma forget_derivation (f : Tate K r) :
    forget (derivation f) = PowerSeries.derivative (forget f) := rfl

@[fun_prop] lemma continuous_derivation : Continuous (derivation : Tate K r → _) := by
  refine ((derivation (K := K) (r := r)).toLinearMap.mkContinuous r⁻¹ ?_).continuous
  intro f
  exact norm_le_iff.mpr fun i => (f.coeff_derivative_le i).trans
    (mul_le_mul_of_nonneg_left (f.coeff_le _) (inv_nonneg.mpr hr.out.le))

@[simp] lemma derivation_var : derivation (var : Tate K r) = 1 :=
  forget_injective derivative_X

lemma derivation_translate [CompleteSpace K] {a : K} (ha : ‖a‖ ≤ r) (f : Tate K r) :
    derivation (translate ha f) = translate ha (derivation f) := by
  induction f using induction with
  | closed =>
    exact isClosed_eq (continuous_derivation.comp (continuous_translate ha))
      ((continuous_translate ha).comp continuous_derivation)
  | add _ _ i j => rw [map_add, map_add, map_add, map_add, i, j]
  | power _ _ =>
    simp [Derivation.map_smul, Derivation.leibniz_pow]

end Tate
end PowerSeries
