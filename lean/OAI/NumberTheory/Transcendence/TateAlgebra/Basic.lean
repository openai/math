module

public import Mathlib.RingTheory.MvPowerSeries.Restricted
public import Mathlib.RingTheory.MvPowerSeries.GaussNorm
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Algebra.Order.Positive.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Multivariate Tate algebra

Restricted series of radius r. Linear extension from monomials;
evaluation into Banach algebras; restriction of radius.

Models also on (and in part adapts code from)
`OAI.NumberTheory.Transcendence.Shared.TateAlgebra` (univariate).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TateAlgebra

open Filter Topology

abbrev Radius := {r : ℝ // 0 < r}

variable {ι : Type*}

section Monomial

variable {R S : Type*} [CommMonoid R] [CommMonoid S]

def mon (x : ι → R) (d : ι →₀ ℕ) : R :=
  d.prod (fun i n => x i ^ n)

@[simp] lemma mon_zero (x : ι → R) : mon x 0 = 1 := by simp [mon]

lemma mon_add (x : ι → R) (a b : ι →₀ ℕ) :
    mon x (a + b) = mon x a * mon x b := by
  exact Finsupp.prod_add_index' (by simp) (by simp [pow_add])

@[simp] lemma mon_single (x : ι → R) (i : ι) (n : ℕ) :
    mon x (.single i n) = x i ^ n := by simp [mon]

lemma mon_const (a : R) (d : ι →₀ ℕ) :
    mon (fun _ => a) d = a ^ Finsupp.degree d := by
  rw [mon, Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

lemma mon_fintype [Fintype ι] (x : ι → R) (d : ι →₀ ℕ) :
    mon x d = ∏ i, (x i) ^ d i :=
  Finsupp.prod_fintype _ _ (by simp)

lemma map_mon {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (x : ι → R) (d : ι →₀ ℕ) :
    f (mon x d) = mon (fun i => f (x i)) d := by
  simp only [mon, Finsupp.prod, map_prod, map_pow]

end Monomial

section

variable {A : Type*} [NormedCommRing A] [NormOneClass A]

lemma norm_mon_le {x : ι → A} {c : ι → ℝ} (h : ∀ i, ‖x i‖ ≤ c i) (d : ι →₀ ℕ) :
    ‖mon x d‖ ≤ mon c d := by
  unfold mon Finsupp.prod
  refine (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (by intros; positivity) fun i _ =>
    (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (h i) _))

lemma norm_mon_le_pow {x : ι → A} {r : ℝ} (h : ∀ i, ‖x i‖ ≤ r) (d : ι →₀ ℕ) :
    ‖mon x d‖ ≤ r ^ Finsupp.degree d := by
  rw [← mon_const]
  exact norm_mon_le h d

end

variable (ι)
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable (r : Radius)

open MvPowerSeries

def subalgebra : Subalgebra K (MvPowerSeries ι K) where
  carrier := {F | IsRestricted (fun _ => (r : ℝ)) F}
  add_mem' := isRestricted.add _
  mul_mem' := isRestricted.mul _
  algebraMap_mem' := isRestricted_C _

/-- Tate algebra of radius r (strictly positive). -/
def T : Type _ := subalgebra ι K r
deriving CommRing, Algebra K

variable {ι K r}

namespace T

def series : T ι K r →ₐ[K] MvPowerSeries ι K := (subalgebra ι K r).val

lemma series_injective : Function.Injective (series (ι := ι) (K := K) (r := r)) :=
  Subtype.val_injective

def coeff (d : ι →₀ ℕ) : T ι K r →ₗ[K] K :=
  (MvPowerSeries.coeff d).comp series.toLinearMap

@[ext]
lemma ext {f g : T ι K r} (h : ∀ d, coeff d f = coeff d g) : f = g :=
  series_injective (MvPowerSeries.ext h)

lemma restricted (f : T ι K r) : IsRestricted (fun _ => (r : ℝ)) (series f) :=
  f.property

instance : Norm (T ι K r) :=
  ⟨fun f => gaussNorm norm (fun _ => (r : ℝ)) (series f)⟩

lemma hasGaussNorm (f : T ι K r) : HasGaussNorm norm (fun _ => (r : ℝ)) (series f) :=
  Tendsto.bddAbove_range_of_cofinite f.restricted

omit [IsUltrametricDist K] in
lemma restricted_iff (F : MvPowerSeries ι K) :
    IsRestricted (fun _ => (r : ℝ)) F ↔
    Tendsto (fun d => ‖MvPowerSeries.coeff d F‖ * (r : ℝ) ^ Finsupp.degree d)
      cofinite (𝓝 0) := by
  simp only [IsRestricted, ← mon_const, mon]

lemma decay (f : T ι K r) :
    Tendsto (fun d => ‖coeff d f‖ * (r : ℝ) ^ Finsupp.degree d) cofinite (𝓝 0) :=
  (restricted_iff _).mp f.restricted

lemma norm_eq (f : T ι K r) :
    ‖f‖ = ⨆ d, ‖coeff d f‖ * (r : ℝ) ^ Finsupp.degree d := by
  simp_rw [← mon_const]
  rfl

lemma norm_le_iff {f : T ι K r} {a : ℝ} :
    ‖f‖ ≤ a ↔ ∀ d, ‖coeff d f‖ * (r : ℝ) ^ Finsupp.degree d ≤ a := by
  rw [norm_eq]
  exact ciSup_le_iff f.decay.bddAbove_range_of_cofinite

lemma coeff_le (f : T ι K r) (d : ι →₀ ℕ) :
    ‖coeff d f‖ * (r : ℝ) ^ Finsupp.degree d ≤ ‖f‖ :=
  norm_le_iff.mp le_rfl _

lemma norm_add_le_max (f g : T ι K r) :
    ‖f + g‖ ≤ max ‖f‖ ‖g‖ :=
  gaussNorm_add_le_max norm _ (series f) (series g) (fun _ => r.property.le)
    norm_nonneg IsUltrametricDist.norm_add_le_max f.hasGaussNorm g.hasGaussNorm

lemma normedSpaceCore : NormedSpace.Core K (T ι K r) where
  norm_nonneg f := gaussNorm_nonneg norm _ (series f) norm_nonneg
  norm_smul c f := by
    rw [norm_eq, norm_eq, Real.mul_iSup_of_nonneg (norm_nonneg _)]
    simp only [map_smul, norm_smul, mul_assoc]
  norm_triangle f g := by
    have h (f : T ι K r) : 0 ≤ ‖f‖ := gaussNorm_nonneg norm _ (series f) norm_nonneg
    exact (norm_add_le_max f g).trans
      (max_le (le_add_of_nonneg_right (h g)) (le_add_of_nonneg_left (h f)))
  norm_eq_zero_iff f :=
    (gaussNorm_eq_zero_iff norm _ (series f) norm_zero norm_nonneg
      (fun _ => norm_eq_zero.mp) (fun _ => r.property) f.hasGaussNorm).trans
        (map_eq_zero_iff _ series_injective)

instance : NormedAddCommGroup (T ι K r) := .ofCore normedSpaceCore

instance : IsUltrametricDist (T ι K r) :=
  .isUltrametricDist_of_isNonarchimedean_norm norm_add_le_max

instance : NormedCommRing (T ι K r) where
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le f g :=
    gaussNorm_mul_le norm _ (series f) (series g) (fun _ => r.property.le)
      norm_nonneg norm_mul_le IsUltrametricDist.norm_add_le_max norm_zero
      f.hasGaussNorm g.hasGaussNorm

instance : NormedAlgebra K (T ι K r) where
  norm_smul_le c f := (normedSpaceCore.norm_smul c f).le

/-- Variable. -/
def X (i : ι) : T ι K r :=
  ⟨MvPowerSeries.X i, isRestricted_monomial _ _ _⟩

lemma series_mon (d : ι →₀ ℕ) :
    series (mon X d : T ι K r) = MvPowerSeries.monomial d 1 := by
  rw [map_mon]
  change mon MvPowerSeries.X d = _
  simpa [mon] using (MvPowerSeries.monomial_eq d (fun _ => (1 : K))).symm

lemma coeff_mon [DecidableEq ι] (d e : ι →₀ ℕ) :
    coeff d (mon X e : T ι K r) = if d = e then 1 else 0 := by
  change MvPowerSeries.coeff d (series _) = _
  rw [series_mon, coeff_monomial]

@[simp]
lemma norm_mon (d : ι →₀ ℕ) :
    ‖(mon X d : T ι K r)‖ = (r : ℝ) ^ Finsupp.degree d := by
  classical
  refine le_antisymm (norm_le_iff.mpr fun e => ?_) ?_
  · by_cases h : e = d
    · subst e; simp [coeff_mon]
    · simpa only [coeff_mon, ite_eq_right h, norm_zero, zero_mul] using pow_nonneg r.property.le _
  · simpa [coeff_mon] using coeff_le (mon X d : T ι K r) d

instance : NormOneClass (T ι K r) where
  norm_one := by simpa using norm_mon (K := K) (r := r) (0 : ι →₀ ℕ)

@[simp]
lemma norm_X (i : ι) : ‖(X i : T ι K r)‖ = r := by
  simpa using norm_mon (K := K) (r := r) (.single i 1)

def coeffCLM (d : ι →₀ ℕ) : T ι K r →L[K] K :=
  (coeff d).mkContinuous (((r : ℝ) ^ Finsupp.degree d)⁻¹)
    (fun f => by
      rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos r.property _)]
      exact coeff_le _ _)

instance [CompleteSpace K] : CompleteSpace (T ι K r) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose a ha using fun d => cauchySeq_tendsto_of_complete
    ((coeffCLM d).uniformContinuous.comp_cauchySeq hu)
  have h (ε : ℝ) (he : 0 < ε) :
      ∃ N, ∀ n ≥ N, ∀ d,
        ‖coeff d (u n) - a d‖ * (r : ℝ) ^ Finsupp.degree d ≤ ε := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε he
    refine ⟨N, fun n hn d => le_of_tendsto
      (((ha d).const_sub _).norm.mul_const _) ?_⟩
    refine (eventually_ge_atTop N).mono fun m hm => ?_
    change ‖coeff d (u n) - coeff d (u m)‖ * _ ≤ _
    rw [← map_sub]
    exact (coeff_le _ _).trans (by rw [← dist_eq_norm]; exact (hN n hn m hm).le)
  have hr : IsRestricted (fun _ => (r : ℝ)) (show MvPowerSeries ι K from a) := by
    refine (restricted_iff _).mpr (Metric.tendsto_nhds.mpr fun ε he => ?_)
    obtain ⟨N, hN⟩ := h _ (half_pos he)
    filter_upwards [(u N).decay.eventually (gt_mem_nhds (half_pos he))] with d hd
    have hp := pow_nonneg r.property.le (Finsupp.degree d)
    change dist (‖a d‖ * _) 0 < _
    rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hp)]
    have hi := mul_le_mul_of_nonneg_right
      (norm_sub_le (coeff d (u N)) (coeff d (u N) - a d)) hp
    rw [sub_sub_cancel, add_mul] at hi
    exact ((hi.trans_lt (add_lt_add_of_lt_of_le hd (hN _ le_rfl d))).trans_eq (add_halves ε))
  let f : T ι K r := ⟨a, hr⟩
  refine ⟨f, Metric.tendsto_atTop.mpr fun ε he => ?_⟩
  obtain ⟨N, hN⟩ := h _ (half_pos he)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_le_iff.mpr fun d => ?_) (half_lt_self he)
  rw [map_sub]
  exact hN n hn d

variable [CompleteSpace K]

lemma hasSum (f : T ι K r) :
    HasSum (fun d => coeff d f • mon X d) f := by
  classical
  have hs : Summable (fun d => (coeff d f • mon X d : T ι K r)) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
      tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_smul, norm_mon] using f.decay
  obtain ⟨g, hg⟩ := hs
  suffices e : g = f from e ▸ hg
  ext d
  have he := hg.mapL (coeffCLM d)
  simpa [coeffCLM, coeff_mon] using he.tsum_eq.symm

@[elab_as_elim]
lemma induction {p : T ι K r → Prop} (closed : IsClosed {f | p f})
    (monomial : ∀ (a : K) d, p (a • mon X d))
    (add : ∀ f g, p f → p g → p (f + g))
    (f : T ι K r) : p f := by
  refine closed.mem_of_tendsto f.hasSum (Eventually.of_forall fun s => ?_)
  exact Finset.sum_induction _ _ add (by simpa using monomial 0 0) (fun _ _ => monomial ..)

section Extend

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace K A]
  [IsUltrametricDist A] [CompleteSpace A]
variable {g : (ι →₀ ℕ) → A} {C : ℝ}
  (hg : ∀ d, ‖g d‖ ≤ (r : ℝ) ^ Finsupp.degree d * C)

include hg
omit [CompleteSpace K]

lemma summable (f : T ι K r) : Summable fun d => coeff d f • g d := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  refine squeeze_zero_norm (fun d => ?_) (f.decay.mul_const C |>.trans ?_)
  · rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg d) (norm_nonneg _)
  · simp

omit [CompleteSpace A] in
lemma tsum_le (f : T ι K r) : ‖∑' d, coeff d f • g d‖ ≤ C * ‖f‖ := by
  have hC : 0 ≤ C := (norm_nonneg (g 0)).trans (by simpa using hg 0)
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun d => ?_
  rw [norm_smul, mul_comm C]
  refine (mul_le_mul_of_nonneg_left (hg d) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coeff_le ..) hC

-- Certain canonical maps are kept opaque, to simplify kernel defeq checks.
opaque liftData : {φ : T ι K r →L[K] A // ∀ f, φ f = ∑' d, coeff d f • g d} :=
  ⟨LinearMap.mkContinuous {
    toFun := fun f => ∑' d, coeff d f • g d
    map_add' := fun f f' => by
      simp only [map_add, add_smul]
      exact (summable hg f).tsum_add (summable hg f')
    map_smul' := fun c f => by
      simp only [map_smul, smul_assoc, RingHom.id_apply]
      exact ((summable hg f).hasSum.const_smul c).tsum_eq
  } C (tsum_le hg), fun _ => rfl⟩

/-- Continuous linear extension from the monomial system. -/
def lift : T ι K r →L[K] A := (liftData hg).val

lemma lift_apply (f : T ι K r) :
    lift hg f = ∑' d, coeff d f • g d := (liftData hg).property f

lemma norm_lift_le (f : T ι K r) : ‖lift hg f‖ ≤ C * ‖f‖ := by
  rw [lift_apply]; exact tsum_le hg f

lemma lift_mon (d : ι →₀ ℕ) :
    lift hg (mon X d : T ι K r) = g d := by
  classical
  rw [lift_apply]
  simp [coeff_mon]

end Extend

section Eval

variable {A : Type*} [NormedCommRing A] [NormOneClass A] [NormedAlgebra K A]
  [IsUltrametricDist A] [CompleteSpace A]
variable {x : ι → A} (hx : ∀ i, ‖x i‖ ≤ (r : ℝ))

include hx

omit [IsUltrametricDist A] [CompleteSpace A] in
lemma eval_bound (d : ι →₀ ℕ) :
    ‖mon x d‖ ≤ (r : ℝ) ^ Finsupp.degree d * 1 := by
  rw [mul_one]; exact norm_mon_le_pow hx d

/-- Bounded substitution. -/
def eval : T ι K r →ₐ[K] A :=
  .ofLinearMap (lift (eval_bound hx)).toLinearMap
    (by simpa using lift_mon (K := K) (eval_bound hx) 0)
    (by
      intro f g
      simp only [ContinuousLinearMap.coe_coe]
      induction f using induction with
      | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | add _ _ i j => rw [add_mul, map_add, map_add, add_mul, i, j]
      | monomial a i =>
        induction g using induction with
        | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
        | add _ _ i j => rw [mul_add, map_add, map_add, mul_add, i, j]
        | monomial b j =>
          rw [smul_mul_smul_comm, ← mon_add, map_smul, map_smul, map_smul,
            smul_mul_smul_comm, lift_mon, lift_mon, lift_mon, mon_add])

lemma continuous_eval : Continuous (eval hx : T ι K r → A) :=
  (lift (eval_bound hx)).continuous

lemma norm_eval_le (f : T ι K r) : ‖eval hx f‖ ≤ ‖f‖ :=
  (norm_lift_le (eval_bound hx) f).trans (one_mul _).le

lemma eval_mon (d : ι →₀ ℕ) :
    eval hx (mon X d : T ι K r) = mon x d :=
  lift_mon (eval_bound hx) d

@[simp]
lemma eval_X (i : ι) : eval hx (X i : T ι K r) = x i := by
  simpa using eval_mon (K := K) hx (.single i 1)

end Eval

lemma hasSum_map {A : Type*} [CommRing A] [Algebra K A] [TopologicalSpace A]
    (F : T ι K r →ₐ[K] A) (h : Continuous F) (f : T ι K r) :
    HasSum (fun d => coeff d f • mon (fun i => F (X i)) d) (F f) := by
  simpa only [Function.comp_def, map_smul, map_mon] using f.hasSum.map F h

lemma map_unique {A : Type*} [CommRing A] [Algebra K A] [TopologicalSpace A] [T2Space A]
    (F G : T ι K r →ₐ[K] A) (hf : Continuous F) (hg : Continuous G)
    (he : ∀ i, F (X i) = G (X i)) (f : T ι K r) : F f = G f :=
  (hasSum_map F hf f).unique (by simp_rw [he]; exact hasSum_map G hg f)

section Restrict

variable {s t : Radius}

omit [CompleteSpace K]

lemma res_le (h : s ≤ r) : subalgebra ι K r ≤ subalgebra ι K s :=
  fun _ hf => (restricted_iff (r := s) _).mpr
    (squeeze_zero
      (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg s.property.le _))
      (fun _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.property.le h _) (norm_nonneg _))
      ((restricted_iff (r := r) _).mp hf))

-- Exact syntactic form avoids a very costly defeq.
private lemma val_inclusion {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {S T : Subalgebra R A} (h : S ≤ T) (x : S) :
    T.val (Subalgebra.inclusion h x) = S.val x := rfl

lemma exists_res (h : s ≤ r) :
    ∃ φ : T ι K r →ₐ[K] T ι K s, ∀ f, series (φ f) = series f :=
  ⟨Subalgebra.inclusion (res_le h), val_inclusion (res_le (ι := ι) (K := K) h)⟩

/-- Radius restriction. Opaque via choice to prevent accidental
expensive defeqs. -/
def res (h : s ≤ r) : T ι K r →ₐ[K] T ι K s := (exists_res h).choose

@[simp] lemma series_res (h : s ≤ r) (f : T ι K r) :
    series (res h f) = series f := (exists_res h).choose_spec f

@[simp] lemma coeff_res (h : s ≤ r) (f : T ι K r) (d) :
    coeff d (res h f) = coeff d f := by
  change MvPowerSeries.coeff d (series (res h f)) = _
  rw [series_res]; rfl

lemma series_X (i : ι) : series (X i : T ι K r) = MvPowerSeries.X i := rfl

@[simp] lemma res_X (h : s ≤ r) (i : ι) :
    res h (X i : T ι K r) = X i := by apply series_injective; rw [series_res, series_X, series_X]

lemma res_injective (h : s ≤ r) : Function.Injective (res (ι := ι) (K := K) h) := by
  intro f g he
  apply series_injective
  rw [← series_res h, ← series_res h g, he]

lemma res_res (h : s ≤ r) (h' : t ≤ s) (f : T ι K r) :
    res h' (res h f) = res (h'.trans h) f := by apply series_injective; simp

lemma norm_res_le (h : s ≤ r) (f : T ι K r) : ‖res h f‖ ≤ ‖f‖ := by
  refine norm_le_iff.mpr fun d => ?_
  rw [coeff_res]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.property.le h _) (norm_nonneg _)).trans
    (coeff_le f d)

lemma continuous_res (h : s ≤ r) : Continuous (res (ι := ι) (K := K) h) :=
  ((res h).toLinearMap.mkContinuous 1
    (fun f => (norm_res_le h f).trans (one_mul _).ge)).continuous

end Restrict

end T

/-! ## Washnitzer algebra -/

def above := 𝓝[>] (1 : Radius)

instance : above.NeBot :=
  inferInstanceAs (𝓝[>] (⟨1, by simp⟩ : Set.Ioi (0 : ℝ))).NeBot

lemma gt_one : ∀ᶠ s in above, 1 < s :=
  self_mem_nhdsWithin

lemma tendsto_coe : Tendsto (fun r : Radius => (r : ℝ)) above (𝓝 1) :=
  continuous_subtype_val.continuousWithinAt

lemma eventually_le (hr : 1 < r) : ∀ᶠ s in above, s ≤ r :=
  tendsto_coe.eventually (ge_mem_nhds hr)

variable (ι K)

def wash : Subalgebra K (T ι K 1) where
  carrier := {f | ∀ᶠ r in above, ∀ (h : 1 < r), f ∈ (T.res h.le).range}
  algebraMap_mem' _ := by
    simp only [Set.mem_ofPred]
    exact .of_forall fun _ _ => Subalgebra.algebraMap_mem _ _
  add_mem' := by
    simp only [Set.mem_ofPred]
    exact fun hf hg => (hf.and hg).mono fun _ e h => add_mem (e.1 h) (e.2 h)
  mul_mem' := by
    simp only [Set.mem_ofPred]
    exact fun hf hg => (hf.and hg).mono fun _ e h => mul_mem (e.1 h) (e.2 h)

lemma mem_wash (f : T ι K 1) :
    f ∈ wash ι K ↔ ∀ᶠ r in above, ∀ (h : 1 < r), f ∈ (T.res h.le).range :=
  Iff.rfl

/-- Washnitzer algebra. -/
abbrev W := ↥(wash ι K)

variable {ι K}

opaque toWData (hr : 1 < r) :
    {φ : T ι K r →ₐ[K] W ι K // ∀ f, (wash ι K).val (φ f) = T.res hr.le f} :=
  ⟨(T.res hr.le).codRestrict _ fun f => (mem_wash ..).mpr <| (eventually_le hr).mono fun _ hs _ =>
    ⟨T.res hs f, T.res_res ..⟩, fun _ => rfl⟩

def toW (hr : 1 < r) : T ι K r →ₐ[K] W ι K := (toWData hr).val

namespace W

def incl : W ι K →ₐ[K] T ι K 1 := (wash ι K).val

lemma incl_injective : Function.Injective (incl (ι := ι) (K := K)) :=
  Subtype.val_injective

lemma continuous_incl : Continuous (incl (ι := ι) (K := K)) :=
  continuous_subtype_val

@[simp]
lemma norm_incl (f : W ι K) : ‖incl f‖ = ‖f‖ := rfl

@[simp]
lemma incl_toW (hr : 1 < r) (f : T ι K r) :
    incl (toW hr f) = T.res hr.le f := (toWData hr).property f

lemma eventually_lift (f : W ι K) : ∀ᶠ r in above, ∃ (hr : 1 < r), ∃ g, toW hr g = f := by
  filter_upwards [gt_one, (mem_wash ..).mp f.property] with r hr he
  obtain ⟨g, hg⟩ := he hr
  exact ⟨hr, g, incl_injective ((incl_toW ..).trans hg)⟩

def X (i : ι) : W ι K :=
  ⟨T.X i, (mem_wash ..).mpr <| .of_forall fun _ _ => ⟨T.X i, T.res_X ..⟩⟩

@[simp]
lemma incl_X (i : ι) : incl (X i : W ι K) = T.X i := rfl

@[simp]
lemma toW_X (hr : 1 < r) (i : ι) : toW hr (T.X i : T ι K r) = X i :=
  incl_injective (by simp)

@[simp]
lemma norm_X (i : ι) : ‖(X i : W ι K)‖ = 1 := by
  rw [← norm_incl, incl_X, T.norm_X]
  rfl

lemma eventually_norm {C : ℝ} (f : W ι K) (hc : ‖f‖ < C) :
    ∀ᶠ r in above, ∃ (hr : 1 < r), ∃ g, toW hr g = f ∧ ‖g‖ ≤ C := by
  obtain ⟨R, hR, g, rfl⟩ := (eventually_lift f).exists
  have Cpos := (norm_nonneg _).trans_lt hc
  let term d (s : Radius) := ‖T.coeff d g‖ * (s : ℝ) ^ Finsupp.degree d
  have ev (d) : ∀ᶠ r in above, term d r ≤ C :=
    (tendsto_const_nhds.mul (tendsto_coe.pow _)).eventually <|
      ge_mem_nhds <| by
        rw [← norm_incl, incl_toW] at hc
        have e := (T.coeff_le (T.res hR.le g) d).trans_lt hc
        rw [T.coeff_res] at e
        exact e
  let S := {d | term d R ≤ C}ᶜ
  have sm : S.Finite :=
    g.decay.eventually (ge_mem_nhds Cpos)
  have ev' : ∀ᶠ r in above, ∀ d ∈ S, term d r ≤ C :=
    sm.eventually_all.mpr fun d _ => ev d
  filter_upwards [gt_one, eventually_le hR, ev'] with r hr hr' he
  refine ⟨hr, T.res hr' g, incl_injective (by rw [incl_toW, incl_toW, T.res_res]), ?_⟩
  refine T.norm_le_iff.mpr fun d => ?_
  rw [T.coeff_res]
  by_cases h : term d R ≤ C
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.property.le hr' _) (norm_nonneg _)).trans h
  · exact he d h

def coeff (d : ι →₀ ℕ) : W ι K →ₗ[K] K :=
  (T.coeff d).comp incl.toLinearMap

variable [CompleteSpace K]

lemma hasSum (f : W ι K) : HasSum (fun d => coeff d f • mon X d) f := by
  rw [HasSum]
  have hi : IsInducing (incl (ι := ι) (K := K)) := .subtypeVal
  rw [hi.tendsto_nhds_iff]
  simp only [Function.comp_def, map_sum, map_smul, map_mon, incl_X]
  exact T.hasSum _

lemma hasSum_map {A : Type*} [CommRing A] [Algebra K A] [TopologicalSpace A]
    (F : W ι K →ₐ[K] A) (h : Continuous F) (f : W ι K) :
    HasSum (fun d => coeff d f • mon (fun i => F (X i)) d) (F f) := by
  simpa only [Function.comp_def, map_smul, map_mon] using f.hasSum.map F h

lemma map_unique {A : Type*} [CommRing A] [Algebra K A] [TopologicalSpace A] [T2Space A]
    (F G : W ι K →ₐ[K] A) (hf : Continuous F) (hg : Continuous G)
    (he : ∀ i, F (X i) = G (X i)) (f : W ι K) : F f = G f :=
  (hasSum_map F hf f).unique (by simp_rw [he]; exact hasSum_map G hg f)

@[elab_as_elim]
lemma induction {p : W ι K → Prop} (closed : IsClosed {f | p f})
    (monomial : ∀ (a : K) d, p (a • mon X d))
    (add : ∀ f g, p f → p g → p (f + g))
    (f : W ι K) : p f := by
  refine closed.mem_of_tendsto f.hasSum (Eventually.of_forall fun s => ?_)
  exact Finset.sum_induction _ _ add (by simpa using monomial 0 0) (fun _ _ => monomial ..)

omit [CompleteSpace K] in
lemma norm_toW_le (hr : 1 < r) (f : T ι K r) : ‖toW hr f‖ ≤ ‖f‖ := by
  rw [← norm_incl, incl_toW]
  exact T.norm_res_le ..

omit [CompleteSpace K] in
lemma continuous_toW (hr : 1 < r) : Continuous (toW (ι := ι) (K := K) hr) :=
  ((toW hr).toLinearMap.mkContinuous 1 (fun f =>
    (norm_toW_le hr f).trans (one_mul _).ge)).continuous

section Eval

variable {A : Type*} [NormedCommRing A] [NormOneClass A] [NormedAlgebra K A]
  [IsUltrametricDist A] [CompleteSpace A]
variable {x : ι → A} (hx : ∀ i, ‖x i‖ ≤ 1)

/-- Evaluation on bounded tuples in a Banach algebra. -/
def eval : W ι K →ₐ[K] A :=
  (T.eval (r := 1) hx).comp incl

lemma continuous_eval : Continuous (eval hx : W ι K → A) :=
  (T.continuous_eval (r := 1) hx).comp continuous_incl

lemma norm_eval_le (f : W ι K) : ‖eval hx f‖ ≤ ‖f‖ :=
  T.norm_eval_le (r := 1) hx (incl f)

@[simp]
lemma eval_X (i : ι) : eval hx (X i : W ι K) = x i := by
  simp [eval]

end Eval
end W

lemma cont_comp {R A B C : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring C]
    [Algebra R A] [Algebra R B] [Algebra R C]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {f : A →ₐ[R] B} {g : B →ₐ[R] C} (hg : Continuous g) (hf : Continuous f) :
    Continuous (g.comp f) :=
  hg.comp hf

namespace W

variable [CompleteSpace K]

section Subst

variable {κ : Type*} {x : ι → W κ K} (hx : ∀ i, ‖x i‖ ≤ 1)

omit [CompleteSpace K] in
lemma incl_bound (hx : ∀ i, ‖x i‖ ≤ 1) : ∀ i, ‖incl (x i)‖ ≤ 1 := by simpa

lemma eval_toW {s : Radius} (hr : 1 < r) (hs : 1 < s)
    {y : ι → T κ K s} (hy : ∀ i, ‖y i‖ ≤ (r : ℝ)) (he : ∀ i, toW hs (y i) = x i)
    (f : T ι K r) :
    eval (incl_bound hx) (toW hr f) = incl (toW hs (T.eval hy f)) := by
  refine T.map_unique ((eval (incl_bound hx)).comp (toW hr))
    (incl.comp ((toW hs).comp (T.eval hy)))
    (cont_comp (continuous_eval _) (continuous_toW _))
    (cont_comp continuous_incl (cont_comp (continuous_toW _) (T.continuous_eval _))) ?_ f
  intro i
  simp only [AlgHom.comp_apply, toW_X, T.eval_X, eval_X, he]

variable [Finite ι]

lemma eval_mem (f : W ι K) :
    eval (incl_bound hx) f ∈ wash κ K := by
  obtain ⟨r, hr, g, rfl⟩ := (eventually_lift f).exists
  have ev (i) := eventually_norm (C := (r : ℝ)) (x i) ((hx i).trans_lt hr)
  obtain ⟨s, hs, h⟩ := (gt_one.and (eventually_all.mpr ev)).exists
  choose y he hy using fun i => (h i).choose_spec
  rw [eval_toW hx hr hs hy he]
  exact (toW hs _).property

opaque bindData :
    {φ : W ι K →ₐ[K] W κ K // ∀ f, incl (φ f) = eval (incl_bound hx) f} :=
  ⟨(eval (incl_bound hx)).codRestrict _ (eval_mem hx), fun _ => rfl⟩

/-- Bounded substitution in W. -/
def bind : W ι K →ₐ[K] W κ K := (bindData hx).val

lemma incl_bind (f : W ι K) : incl (bind hx f) = eval (incl_bound hx) f := (bindData hx).property f

@[simp]
lemma bind_X (i : ι) : bind hx (X i) = x i :=
  incl_injective (by rw [incl_bind, eval_X])

lemma norm_bind_le (f : W ι K) : ‖bind hx f‖ ≤ ‖f‖ := by
  rw [← norm_incl, incl_bind]
  exact norm_eval_le ..

lemma continuous_bind : Continuous (bind hx) :=
  ((bind hx).toLinearMap.mkContinuous 1
    (fun f => (norm_bind_le hx f).trans (one_mul _).ge)).continuous

lemma bind_toW {s : Radius} (hr : 1 < r) (hs : 1 < s)
    {y : ι → T κ K s} (hy : ∀ i, ‖y i‖ ≤ (r : ℝ)) (he : ∀ i, toW hs (y i) = x i)
    (f : T ι K r) :
    bind hx (toW hr f) = toW hs (T.eval hy f) :=
  incl_injective ((incl_bind ..).trans (eval_toW hx hr hs hy he f))

end Subst

end W

variable [CompleteSpace K] {κ : Type*}

namespace T

def rename (e : ι → κ) : T ι K r →ₐ[K] T κ K r :=
  eval (x := X ∘ e) (by simp)

lemma continuous_rename (e : ι → κ) : Continuous (rename (K := K) (r := r) e) :=
  continuous_eval _

lemma norm_rename_le (e : ι → κ) (f : T ι K r) : ‖rename e f‖ ≤ ‖f‖ := by
  unfold rename
  exact norm_eval_le ..

@[simp]
lemma rename_X (e : ι → κ) (i : ι) : rename e (X i : T ι K r) = X (e i) := by
  simp [rename]

end T

namespace W

variable [Finite ι]

def rename (e : ι → κ) : W ι K →ₐ[K] W κ K :=
  bind (x := X ∘ e) (by simp)

lemma continuous_rename (e : ι → κ) : Continuous (rename (K := K) e) :=
  continuous_bind _

@[simp]
lemma rename_X (e : ι → κ) (i : ι) : rename e (X i : W ι K) = X (e i) := by
  simp [rename]

lemma rename_toW (e : ι → κ) (hr : 1 < r) (f : T ι K r) :
    rename e (toW hr f) = toW hr (T.rename e f) := by
  unfold rename T.rename
  exact bind_toW _ hr hr _ (by simp) f

section Equiv

variable [Finite κ]

omit [Finite ι] [Finite κ] in
lemma left_inverse {f : W ι K →ₐ[K] W κ K} {g : W κ K →ₐ[K] W ι K}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ i, g (f (X i)) = X i) :
    Function.LeftInverse g f :=
  map_unique (g.comp f) (.id K _) (cont_comp hg hf) continuous_id h

def renameEquiv (e : ι ≃ κ) : W ι K ≃ₐ[K] W κ K :=
  .ofAlgHom (rename e) (rename e.symm)
    (AlgHom.ext (left_inverse (continuous_rename e.symm) (continuous_rename e) (by simp)))
    (AlgHom.ext (left_inverse (continuous_rename e) (continuous_rename e.symm) (by simp)))

@[simp] lemma renameEquiv_X (e : ι ≃ κ) (i : ι) :
    renameEquiv e (X i : W ι K) = X (e i) := rename_X ..

end Equiv
end W
end OAI.NumberTheory.Transcendence.TateAlgebra
