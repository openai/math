module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.NumberFieldSeries
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-!
# Strict series over qbar

Uses StrictK (strict series over a number field).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic

open PowerSeries Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {i : qbar →+* PadicAlgCl p}
  {a b : PowerSeries qbar}

/-- Strictness as in §2, without specifying a prime or p-adic radius.
(As for G-functions but no holonomicity condition.) -/
structure GSeries (a : PowerSeries qbar) : Prop where
  finite : ∃ K : IntermediateField ℚ qbar,
    FiniteDimensional ℚ K ∧ ∀ k, coeff k a ∈ K
  arch (σ : qbar →+* ℂ) : OverConv (pullNorm σ) 0 a
  denom : DenomGrowth a

lemma Strict.gseries (ha : Strict i a) : GSeries a :=
  ⟨ha.finite, fun σ => (overConv_zero_iff ..).mpr (ha.arch σ), ha.denom⟩

lemma Strict.overConv (ha : Strict i a) : OverConv (pullNorm i) 1 a :=
  ha.decay

lemma GSeries.strict (ha : GSeries a) (h : OverConv (pullNorm i) 1 a) :
    Strict i a :=
  ⟨ha.finite, fun σ => (overConv_zero_iff ..).mp (ha.arch σ), ha.denom, h⟩

lemma OverConv.rescale {K : Type} [Field K] {u : AbsoluteValue K ℝ}
    {a : PowerSeries K} {s : ℝ} (t : K) (hs : 0 ≤ s)
    (ha : OverConv u (u t * s) a) :
    OverConv u s (PowerSeries.rescale t a) := by
  obtain ⟨C, r, hr, hC⟩ := ha
  obtain ⟨r', hs', h⟩ : ∃ r', s < r' ∧ u t * r' ≤ r := by
    rcases (u.nonneg t).eq_or_lt with ht|ht
    · refine ⟨s+1, by simp, ?_⟩
      rw [← ht, zero_mul] at hr ⊢
      exact hr.le
    exact ⟨r / u t, (lt_div_iff₀' ht).mpr hr, (mul_div_cancel₀ _ ht.ne').le⟩
  refine ⟨C, r', hs', fun k => ?_⟩
  rw [coeff_rescale, map_mul, map_pow, mul_comm ((u t) ^ _), mul_assoc, ← mul_pow]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (u.nonneg _) (hs.trans hs'.le)) h k)
    (u.nonneg _)).trans (hC k)

lemma DenomGrowth.rescale (ha : DenomGrowth a) (t : qbar) :
    DenomGrowth (PowerSeries.rescale t a) := by
  obtain ⟨C, hC⟩ := ha
  obtain ⟨e, he, _, ht⟩ := Arith.exists_nat_denom_single t
  refine ⟨e * C, fun k => ?_⟩
  obtain ⟨d, hd, h, ha⟩ := hC k
  refine ⟨e ^ (k+1) * d, by positivity, by rw [mul_pow]; exact Nat.mul_le_mul_left _ h, ?_⟩
  intro j hj
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show j ≤ k + 1 from Nat.le_succ_of_le hj)
  rw [Nat.cast_mul, Nat.cast_pow, coeff_rescale, mul_mul_mul_comm, hl, add_comm j l,
    pow_add, mul_assoc ((e : qbar) ^ l), ← mul_pow]
  exact (((isIntegral_natCast e).pow _).mul (ht.pow _)).mul (ha j hj)

namespace GSeries

open IntermediateField

private lemma finite_pair (ha : GSeries a) (hb : GSeries b) :
    ∃ K : IntermediateField ℚ qbar, FiniteDimensional ℚ K ∧
      (∀ k, coeff k a ∈ K) ∧ ∀ k, coeff k b ∈ K := by
  obtain ⟨K, h, hK⟩ := ha.finite
  obtain ⟨L, h', hL⟩ := hb.finite
  refine ⟨K ⊔ L, inferInstance,
    fun k => (le_sup_left : K ≤ K ⊔ L) (hK k),
    fun k => (le_sup_right : L ≤ K ⊔ L) (hL k)⟩

lemma add (ha : GSeries a) (hb : GSeries b) : GSeries (a+b) := by
  obtain ⟨K, h, ha', hb'⟩ := ha.finite_pair hb
  exact ⟨⟨K, h, fun k => by rw [map_add]; exact K.add_mem (ha' k) (hb' k)⟩,
    fun σ => (ha.arch σ).add (hb.arch σ) le_rfl, ha.denom.add hb.denom⟩

lemma mul (ha : GSeries a) (hb : GSeries b) : GSeries (a*b) := by
  obtain ⟨K, h, ha', hb'⟩ := ha.finite_pair hb
  refine ⟨⟨K, h, fun k => ?_⟩, fun σ => (ha.arch σ).mul (hb.arch σ) le_rfl,
    ha.denom.mul hb.denom⟩
  rw [coeff_mul]
  exact K.sum_mem fun _ _ => K.mul_mem (ha' _) (hb' _)

lemma of_finite (h : ∀ᶠ k in atTop, coeff k a = 0) : GSeries a := by
  obtain ⟨d, hd⟩ := eventually_atTop.mp h
  let f : Fin d → qbar := fun k => coeff k a
  refine ⟨⟨adjoin ℚ (Set.range f), finiteDimensional_adjoin
      (fun x _ => Algebra.IsIntegral.isIntegral x), fun k => ?_⟩,
    fun _ => .finite le_rfl h, .finite h⟩
  by_cases hk : k < d
  · exact subset_adjoin ℚ _ ⟨⟨k, hk⟩, rfl⟩
  · rw [hd k (le_of_not_gt hk)]
    exact zero_mem _

lemma const (c : qbar) : GSeries (C c) := by
  apply of_finite
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp [coeff_C, hk.ne']

lemma map (ha : GSeries a) (τ : qbar →+* qbar) :
    GSeries (PowerSeries.map τ a) := by
  obtain ⟨K, h, ha'⟩ := ha.finite
  refine ⟨⟨K.map τ.toRatAlgHom, inferInstance, fun k => ?_⟩, fun σ => ?_,
    (denomGrowth_map_iff ..).mpr ha.denom⟩
  · rw [coeff_map]
    exact ⟨_, ha' k, rfl⟩
  · simp only [OverConv, coeff_map]
    exact ha.arch (σ.comp τ)

lemma rescale (ha : GSeries a) (t : qbar) :
    GSeries (PowerSeries.rescale t a) := by
  obtain ⟨K, h, ha', ht⟩ := ha.finite_pair (const t)
  refine ⟨⟨K, h, fun k => ?_⟩, fun σ =>
    .rescale t le_rfl (by rw [mul_zero]; exact ha.arch σ), ha.denom.rescale t⟩
  rw [coeff_rescale]
  exact K.mul_mem (_root_.pow_mem (by simpa using ht 0) k) (ha' k)

lemma strict_rescale (ha : GSeries a) (t : qbar)
    (h : OverConv (pullNorm i) ‖i t‖ a) :
    Strict i (PowerSeries.rescale t a) :=
  (ha.rescale t).strict (.rescale t zero_le_one (by rw [mul_one]; exact h))

end GSeries

namespace Strict

lemma add (ha : Strict i a) (hb : Strict i b) :
    Strict i (a+b) :=
  (ha.gseries.add hb.gseries).strict (ha.overConv.add hb.overConv zero_le_one)

lemma mul (ha : Strict i a) (hb : Strict i b) :
    Strict i (a*b) :=
  (ha.gseries.mul hb.gseries).strict (ha.overConv.mul hb.overConv zero_le_one)

lemma map (τ : qbar →+* qbar) (ha : Strict (i.comp τ) a) :
    Strict i (PowerSeries.map τ a) := by
  apply (ha.gseries.map τ).strict
  simp only [OverConv, coeff_map]
  exact ha.decay

lemma comp_isometry (ha : Strict i a) (σ : PadicAlgCl p →+* PadicAlgCl p)
    (hσ : Isometry σ) : Strict (σ.comp i) a := by
  apply ha.gseries.strict
  have : pullNorm (σ.comp i) = pullNorm i := by
    ext x
    exact hσ.norm_map_of_map_zero (map_zero σ) _
  rw [this]
  exact ha.overConv

variable (i)

lemma of_finite (h : ∀ᶠ k in atTop, coeff k a = 0) : Strict i a :=
  (GSeries.of_finite h).strict (.finite zero_le_one h)

lemma polynomial (q : Polynomial qbar) : Strict i q := by
  apply of_finite
  filter_upwards [eventually_gt_atTop q.natDegree] with k hk
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hk]

lemma const (c : qbar) : Strict i (C c) := by
  simpa using polynomial i (Polynomial.C c)

lemma x : Strict i X := by simpa using polynomial i Polynomial.X

lemma zero : Strict i 0 := by simpa using const i 0

lemma one : Strict i 1 := by simpa using const i 1

end Strict

/-! ## Evaluation -/

section
variable {F : Type*} [NormedField F] (σ : qbar →+* F)

@[simp] lemma sval_C (c : qbar) (z : F) : sval σ (C c) z = σ c :=
  svalK_C σ z c

@[simp] lemma sval_X (z : F) : sval σ X z = z := svalK_X σ z

@[simp] lemma sval_zero (z : F) : sval σ 0 z = 0 := svalK_zero σ z

@[simp] lemma sval_one (z : F) : sval σ 1 z = 1 := svalK_one σ z

lemma ne_zero_of_sval {z : F} (h : sval σ a z ≠ 0) : a ≠ 0 :=
  fun e => h (e ▸ sval_zero σ z)

lemma sval_map_qbar (τ : qbar →+* qbar) (z : F) :
    sval σ (map τ a) z = sval (σ.comp τ) a z :=
  sval_map σ τ a z

lemma sval_rescale (t : qbar) (z : F) :
    sval σ (rescale t a) z = sval σ a (σ t * z) := by
  apply tsum_congr
  intro k
  rw [coeff_rescale, map_mul, map_pow, mul_pow, mul_assoc, mul_left_comm]

lemma sval_poly (q : Polynomial qbar) (z : F) :
    sval σ q z = q.eval₂ σ z := by
  unfold sval
  rw [Polynomial.eval₂_eq_sum_range, tsum_eq_sum (s := Finset.range (q.natDegree+1))]
  · simp
  · intro k hk
    have h : q.natDegree < k := Nat.le_of_not_gt (mt Finset.mem_range.mpr hk)
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt h]

end

namespace Strict

lemma arch_add (ha : Strict i a) (hb : Strict i b) (σ : qbar →+* ℂ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), sval σ (a+b) z = sval σ a z + sval σ b z := by
  filter_upwards [(ha.gseries.arch σ).eventually_abs, (hb.gseries.arch σ).eventually_abs]
    with z h k
  exact h.svalK_add k

lemma arch_mul (ha : Strict i a) (hb : Strict i b) (σ : qbar →+* ℂ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), sval σ (a*b) z = sval σ a z * sval σ b z := by
  filter_upwards [(ha.gseries.arch σ).eventually_abs, (hb.gseries.arch σ).eventually_abs]
    with z h k
  exact h.svalK_mul k

lemma arch_hasSum (ha : Strict i a) (σ : qbar →+* ℂ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun k => σ (coeff k a) * z ^ k) (sval σ a z) := by
  filter_upwards [(ha.gseries.arch σ).eventually_abs] with z h
  exact h.hasSum

lemma analyticAt (ha : Strict i a) (σ : qbar →+* ℂ) :
    AnalyticAt ℂ (sval σ a) 0 :=
  (ha.gseries.arch σ).analytic_taylor.1

lemma taylor (ha : Strict i a) (σ : qbar →+* ℂ) :
    taylorSeries 0 (sval σ a) = PowerSeries.map σ a :=
  (ha.gseries.arch σ).analytic_taylor.2

lemma eventually_ne (ha : Strict i a) (ha' : a ≠ 0) (σ : qbar →+* ℂ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), sval σ a z ≠ 0 :=
  (ha.gseries.arch σ).eventually_ne ha'

lemma padic_abs (ha : Strict i a) : Summable fun k => ‖i (coeff k a)‖ := by
  simpa [EvalAbs] using ha.overConv.abs (z := 1) (by simp)

lemma padic_hasSum (ha : Strict i a) : HasSum (fun k => i (coeff k a)) (sval i a 1) := by
  obtain ⟨K, _, hK⟩ := ha.finite
  let : NumberField K := {}
  obtain ⟨E, _, hE⟩ := Arith.PPlace.exists_intermediate p (i.comp K.val.toRingHom)
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] _
  let f (k : ℕ) : E := ⟨i (coeff k a), hE ⟨_, hK k⟩⟩
  have hf : Summable f := Summable.of_norm ha.padic_abs
  have hi : Summable fun k => i (coeff k a) := hf.map E.val continuous_subtype_val
  simpa [sval] using hi.hasSum

lemma padic_add (ha : Strict i a) (hb : Strict i b) :
    sval i (a+b) 1 = sval i a 1 + sval i b 1 := by
  refine (ha.add hb).padic_hasSum.unique ?_
  simp only [map_add]
  exact ha.padic_hasSum.add hb.padic_hasSum

lemma padic_mul (ha : Strict i a) (hb : Strict i b) :
    sval i (a*b) 1 = sval i a 1 * sval i b 1 := by
  rw [← ha.padic_hasSum.tsum_eq, ← hb.padic_hasSum.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm'
      ha.padic_abs ha.padic_hasSum.summable hb.padic_abs hb.padic_hasSum.summable]
  simp [sval, coeff_mul, map_sum]

lemma padic_map (ha : Strict i a) {F : Type*} [NormedField F]
    (σ : PadicAlgCl p →+* F) (hσ : Continuous σ) :
    sval (σ.comp i) a 1 = σ (sval i a 1) := by
  simpa [sval] using (ha.padic_hasSum.map σ hσ).tsum_eq

end Strict

/-! ## Strict fractions -/

variable {x y : PadicAlgCl p} {f g : (qbar →+* ℂ) → ℂ → ℂ}

/-- A strict denominator with value nonzero. -/
def RegularDen (i : qbar →+* PadicAlgCl p) (d : PowerSeries qbar) : Prop :=
  Strict i d ∧ sval i d 1 ≠ 0

/-- Strict representation with specified denominator. -/
def RepOver (i : qbar →+* PadicAlgCl p) (d : PowerSeries qbar)
    (x : PadicAlgCl p) (f : (qbar →+* ℂ) → ℂ → ℂ) : Prop :=
  ∃ a : PowerSeries qbar, Strict i a ∧ x = sval i a 1 / sval i d 1 ∧
    ∀ σ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), f σ z = sval σ a z / sval σ d z

/-- A tuple of complex germs together with a p-adic value, represented
as a fraction of strict series with denominator defined and nonzero at 1. -/
def FracVal (i : qbar →+* PadicAlgCl p)
    (x : PadicAlgCl p) (f : (qbar →+* ℂ) → ℂ → ℂ) : Prop :=
  ∃ d, RegularDen i d ∧ RepOver i d x f

variable {d e : PowerSeries qbar}

lemma RegularDen.eventually_ne (hd : RegularDen i d) (σ : qbar →+* ℂ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), sval σ d z ≠ 0 :=
  hd.1.eventually_ne (ne_zero_of_sval i hd.2) σ

lemma RegularDen.one (i : qbar →+* PadicAlgCl p) :
    RegularDen i 1 :=
  ⟨Strict.one i, by simp⟩

lemma RegularDen.mul (hd : RegularDen i d) (he : RegularDen i e) :
    RegularDen i (d * e) :=
  ⟨hd.1.mul he.1, by rw [hd.1.padic_mul he.1]; exact mul_ne_zero hd.2 he.2⟩

lemma RepOver.extend (h : RepOver i d x f)
    (hd : RegularDen i d) (he : RegularDen i e) :
    RepOver i (d * e) x f := by
  obtain ⟨a, ha, hx, hf⟩ := h
  refine ⟨a * e, ha.mul he.1, ?_, fun σ => ?_⟩
  · rw [hx, ha.padic_mul he.1, hd.1.padic_mul he.1, mul_div_mul_right _ _ he.2]
  · filter_upwards [hf σ, (ha.arch_mul he.1 σ).filter_mono nhdsWithin_le_nhds,
      (hd.1.arch_mul he.1 σ).filter_mono nhdsWithin_le_nhds, he.eventually_ne σ]
      with z hz h₁ h₂ h₃
    rw [hz, h₁, h₂, mul_div_mul_right _ _ h₃]

lemma RepOver.add (h : RepOver i d x f) (h' : RepOver i d y g) :
    RepOver i d (x+y) (f+g) := by
  obtain ⟨a, ha, hx, hf⟩ := h
  obtain ⟨b, hb, hy, hg⟩ := h'
  refine ⟨a + b, ha.add hb, ?_, fun σ => ?_⟩
  · rw [hx, hy, ha.padic_add hb, add_div]
  · filter_upwards [hf σ, hg σ, (ha.arch_add hb σ).filter_mono nhdsWithin_le_nhds]
      with z hz hz' h₁
    rw [Pi.add_apply, Pi.add_apply, hz, hz', h₁, add_div]

namespace FracVal

lemma congr (h : FracVal i x f)
    (he : ∀ σ, f σ =ᶠ[𝓝[≠] (0 : ℂ)] g σ) :
    FracVal i x g := by
  obtain ⟨d, hd, a, ha, hx, hf⟩ := h
  exact ⟨d, hd, a, ha, hx, fun σ =>
    ((he σ).and (hf σ)).mono (fun _ hz => hz.1.symm.trans hz.2)⟩

lemma add (h : FracVal i x f) (h' : FracVal i y g) :
    FracVal i (x+y) (f+g) := by
  obtain ⟨d, hd, hf⟩ := h
  obtain ⟨e, he, hg⟩ := h'
  refine ⟨d * e, hd.mul he, (hf.extend hd he).add ?_⟩
  rw [mul_comm]
  exact hg.extend he hd

lemma mul (h : FracVal i x f) (h' : FracVal i y g) :
    FracVal i (x*y) (f*g) := by
  obtain ⟨d, hd, a, ha, hx, hf⟩ := h
  obtain ⟨e, he, b, hb, hy, hg⟩ := h'
  refine ⟨d * e, hd.mul he, a * b, ha.mul hb, ?_, fun σ => ?_⟩
  · rw [hx, hy, ha.padic_mul hb, hd.1.padic_mul he.1, div_mul_div_comm]
  · filter_upwards [hf σ, hg σ, (ha.arch_mul hb σ).filter_mono nhdsWithin_le_nhds,
      (hd.1.arch_mul he.1 σ).filter_mono nhdsWithin_le_nhds]
      with z hz hz' h₁ h₂
    rw [Pi.mul_apply, Pi.mul_apply, hz, hz', h₁, h₂, div_mul_div_comm]

lemma inv (h : FracVal i x f) (hx : x ≠ 0) :
    FracVal i x⁻¹ f⁻¹ := by
  obtain ⟨d, hd, a, ha, h, hf⟩ := h
  have hne : sval i a 1 ≠ 0 := fun he => hx (by rw [h, he, zero_div])
  refine ⟨a, ⟨ha, hne⟩, d, hd.1, by rw [h, inv_div], fun σ => ?_⟩
  filter_upwards [hf σ] with z hz
  rw [Pi.inv_apply, Pi.inv_apply, hz, inv_div]

lemma of_strict (ha : Strict i a) :
    FracVal i (sval i a 1) (fun σ => sval σ a) :=
  ⟨1, .one i, a, ha, by simp, fun _ => Eventually.of_forall fun _ => by simp⟩

section

variable (i)

lemma polynomial (q : Polynomial qbar) :
    FracVal i (q.eval₂ i 1) (fun σ z => q.eval₂ σ z) := by
  rw [← sval_poly]
  exact (of_strict (Strict.polynomial i q)).congr
    (fun σ => Eventually.of_forall (sval_poly σ q))

lemma const (c : qbar) : FracVal i (i c) (fun σ _ => σ c) := by
  simpa using polynomial i (Polynomial.C c)

lemma rat (b : ℚ) : FracVal i b (fun _ _ => b) := by
  simpa using const i b

lemma zero : FracVal i 0 0 := by
  change FracVal i 0 (fun _ _ => 0)
  simpa using const i 0

lemma one : FracVal i 1 1 := by
  change FracVal i 1 (fun _ _ => 1)
  simpa using const i 1

end

lemma neg (h : FracVal i x f) :
    FracVal i (-x) (-f) := by
  have hm : FracVal i (-1) (-1) := by
    change FracVal i (-1) (fun _ _ => -1)
    simpa using const i (-1)
  simpa using hm.mul h

lemma eq_zero (h : FracVal i x f) (σ : qbar →+* ℂ)
    (he : f σ =ᶠ[𝓝[≠] (0 : ℂ)] 0) : x = 0 := by
  by_contra hx
  obtain ⟨d, hd, a, ha, h, hf⟩ := h
  have hne : a ≠ 0 := fun he => hx (by rw [h, he, sval_zero, zero_div])
  obtain ⟨z, hz, h₁, h₂, h₃⟩ :=
    ((hf σ).and (he.and ((ha.eventually_ne hne σ).and (hd.eventually_ne σ)))).exists
  exact div_ne_zero h₂ h₃ (hz.symm.trans h₁)

lemma unique (h : FracVal i x f) (h' : FracVal i y g)
    (σ : qbar →+* ℂ) (he : f σ =ᶠ[𝓝[≠] (0 : ℂ)] g σ) : x = y := by
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  apply (h.add h'.neg).eq_zero σ
  filter_upwards [he] with z hz
  simp [hz]

lemma sum {α : Type*} (s : Finset α)
    (x : α → PadicAlgCl p) (f : α → (qbar →+* ℂ) → ℂ → ℂ)
    (h : ∀ j, FracVal i (x j) (f j)) :
    FracVal i (∑ j ∈ s, x j) (fun σ z => ∑ j ∈ s, f j σ z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero i
  | @insert j _ hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

lemma common_den {α : Type*} [Fintype α] (x : α → PadicAlgCl p)
    (f : α → (qbar →+* ℂ) → ℂ → ℂ) (h : ∀ j, FracVal i (x j) (f j)) :
    ∃ d, RegularDen i d ∧ ∀ j, RepOver i d (x j) (f j) := by
  classical
  have H (s : Finset α) : ∃ d, RegularDen i d ∧ ∀ j ∈ s, RepOver i d (x j) (f j) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, .one i, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨d, hd, hj⟩ := h j
      obtain ⟨e, he, hs⟩ := ih
      refine ⟨d * e, hd.mul he, fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact hj.extend hd he
      rw [mul_comm]
      exact (hs k hk).extend he hd
  simpa using H Finset.univ

lemma twist (τ : qbar →+* qbar) (h : FracVal (i.comp τ) x f) :
    FracVal i x (fun σ => f (σ.comp τ)) := by
  obtain ⟨d, hd, a, ha, hx, hf⟩ := h
  refine ⟨map τ d, ⟨hd.1.map τ, by rw [sval_map_qbar]; exact hd.2⟩,
    map τ a, ha.map τ, by rwa [sval_map_qbar, sval_map_qbar], fun σ => ?_⟩
  simp only [sval_map_qbar]
  exact hf _

lemma comp_isometry (h : FracVal i x f) (σ : PadicAlgCl p →+* PadicAlgCl p)
    (hσ : Isometry σ) :
    FracVal (σ.comp i) (σ x) f := by
  obtain ⟨d, hd, a, ha, hx, hf⟩ := h
  refine ⟨d, ⟨hd.1.comp_isometry σ hσ, ?_⟩, a, ha.comp_isometry σ hσ, ?_, hf⟩
  · rw [hd.1.padic_map σ hσ.continuous]
    exact (map_ne_zero σ).mpr hd.2
  · rw [hx, map_div₀, hd.1.padic_map σ hσ.continuous, ha.padic_map σ hσ.continuous]

end FracVal

/-! ## Generators -/

open Matrix Groups

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Rational Betti condition on the complex germs. -/
def BettiGerm (P : Pack n) (f : (qbar →+* ℂ) → ℂ → n → ℂ) : Prop :=
  ∀ σ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ b : n → ℚ,
    f σ z = (P σ z).val *ᵥ (fun j => (b j : ℂ))

lemma isGen_iff (i : qbar →+* PadicAlgCl p) (P : Pack n) (x : n → PadicAlgCl p) :
    IsGen i P x ↔ ∃ f, BettiGerm P f ∧ ∀ j, FracVal i (x j) (fun σ z => f σ z j) := by
  constructor
  · rintro ⟨d, a, hd, ha, hd', hx, h⟩
    refine ⟨fun σ z j => sval σ (a j) z / sval σ d z, h, fun j =>
      ⟨d, ⟨hd, hd'⟩, a j, ha j, hx j, fun _ => Eventually.of_forall fun _ => rfl⟩⟩
  · rintro ⟨f, hb, h⟩
    obtain ⟨d, hd, h⟩ := FracVal.common_den _ _ h
    unfold RepOver at h
    choose a ha hx hf using h
    refine ⟨d, a, hd.1, ha, hd.2, hx, fun σ => ?_⟩
    filter_upwards [hb σ, eventually_all.mpr (fun j => hf j σ)]
      with z hz he
    rw [← funext he]
    exact hz

namespace IsGen

variable {P : Pack n} {Q : Pack m}
  {x x' : n → PadicAlgCl p} {y : m → PadicAlgCl p}

lemma rat (b : n → ℚ) : IsGen i 1 (fun j => (b j : PadicAlgCl p)) := by
  rw [isGen_iff]
  refine ⟨fun _ _ j => b j, fun σ => Eventually.of_forall fun z => ⟨b, ?_⟩,
    fun j => FracVal.rat i (b j)⟩
  exact (one_mulVec _).symm

lemma one : IsGen i 1 (1 : n → PadicAlgCl p) := by
  change IsGen i 1 (fun _ : n => 1)
  simpa using rat (i := i) (fun _ : n => 1)

lemma zero : IsGen i P 0 := by
  rw [isGen_iff]
  refine ⟨fun _ _ => 0, fun σ => Eventually.of_forall fun z => ⟨0, ?_⟩,
    fun _ => FracVal.zero i⟩
  simp only [Pi.zero_apply, Rat.cast_zero]
  exact (mulVec_zero (P σ z).val).symm

lemma add (hx : IsGen i P x) (hx' : IsGen i P x') :
    IsGen i P (x + x') := by
  rw [isGen_iff] at hx hx' ⊢
  obtain ⟨f, hf, hx⟩ := hx
  obtain ⟨g, hg, hx'⟩ := hx'
  refine ⟨fun σ z => f σ z + g σ z, fun σ => ?_, fun j => (hx j).add (hx' j)⟩
  filter_upwards [hf σ, hg σ] with z hz hz'
  obtain ⟨b, hb⟩ := hz
  obtain ⟨c, hc⟩ := hz'
  refine ⟨b + c, ?_⟩
  rw [hb, hc, ← mulVec_add]
  exact congrArg _ (funext fun _ => (Rat.cast_add ..).symm)

lemma sum (hx : IsGen i P x) (hy : IsGen i Q y) :
    IsGen i (P.sum Q) (Sum.elim x y) := by
  rw [isGen_iff] at hx hy ⊢
  obtain ⟨f, hf, hx⟩ := hx
  obtain ⟨g, hg, hy⟩ := hy
  refine ⟨fun σ z => Sum.elim (f σ z) (g σ z), fun σ => ?_, ?_⟩
  · filter_upwards [hf σ, hg σ] with z hz hz'
    obtain ⟨b, hb⟩ := hz
    obtain ⟨c, hc⟩ := hz'
    refine ⟨Sum.elim b c, ?_⟩
    rw [hb, hc, Pack.sum, glSum_val, ← fromBlocks_mulVec_sumElim_diag]
    exact congrArg _ (Sum.comp_elim (fun q : ℚ => (q : ℂ)) b c).symm
  · rintro (j|j)
    · exact hx j
    · exact hy j

lemma kronecker (hx : IsGen i P x) (hy : IsGen i Q y) :
    IsGen i (P.kronecker Q) (vecTensor x y) := by
  rw [isGen_iff] at hx hy ⊢
  obtain ⟨f, hf, hx⟩ := hx
  obtain ⟨g, hg, hy⟩ := hy
  refine ⟨fun σ z => vecTensor (f σ z) (g σ z), fun σ => ?_,
    fun j => (hx j.1).mul (hy j.2)⟩
  filter_upwards [hf σ, hg σ] with z hz hz'
  obtain ⟨b, hb⟩ := hz
  obtain ⟨c, hc⟩ := hz'
  refine ⟨vecTensor b c, ?_⟩
  rw [hb, hc, Pack.kronecker, glTens_val, ← kronecker_mulVec_vecTensor]
  exact congrArg _ (funext fun _ => (Rat.cast_mul ..).symm)

lemma twist (τ : qbar →+* qbar) (hx : IsGen (i.comp τ) P x) :
    IsGen i (P.twist τ) x := by
  rw [isGen_iff] at hx ⊢
  obtain ⟨f, hf, hx⟩ := hx
  exact ⟨fun σ => f (σ.comp τ), fun σ => hf _, fun j => (hx j).twist τ⟩

lemma comp_isometry (hx : IsGen i P x) (σ : PadicAlgCl p →+* PadicAlgCl p)
    (hσ : Isometry σ) : IsGen (σ.comp i) P (σ ∘ x) := by
  rw [isGen_iff] at hx ⊢
  obtain ⟨f, hf, hx⟩ := hx
  exact ⟨f, hf, fun j => (hx j).comp_isometry σ hσ⟩

end IsGen

/-! ## Fields -/

variable {V W : PackPred}

open IntermediateField

lemma through_qbar {F : Type} [Field F] [CharZero F] (i j : qbar →+* F) :
    ∃ τ : qbar →+* qbar, i.comp τ = j := by
  let := i.toAlgebra
  exact ⟨(j.toRatAlgHom.restrictNormal qbar).toRingHom,
    RingHom.ext fun x => j.toRatAlgHom.restrictNormal_commutes _ x⟩

lemma range_qbar {F : Type} [Field F] [CharZero F] (i : qbar →+* F) :
    Set.range i = (algebraicClosure ℚ F : Set F) := by
  have hi (x : qbar) : i x ∈ algebraicClosure ℚ F :=
    (Algebra.IsIntegral.isIntegral x).map i.toRatAlgHom
  let f := i.codRestrict _ hi
  let := f.toAlgebra
  have : Algebra.IsAlgebraic qbar (algebraicClosure ℚ F) :=
    @Algebra.IsAlgebraic.tower_top ℚ _ _ _ _ _ _ _ _ _ (algebraicClosure.isAlgebraic ℚ F)
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr hi) ?_
  intro x hx
  have hf : Function.Bijective f := IsAlgClosed.algebraMap_bijective_of_isIntegral
  obtain ⟨y, hy⟩ := hf.2 ⟨x,hx⟩
  exact ⟨y, congrArg Subtype.val hy⟩

lemma algebraic_le_fieldAt (V : PackPred) (p : ℕ) [Fact p.Prime] :
    algebraicClosure ℚ _ ≤ fieldAt V p :=
  le_sup_left

lemma genSet_subset_fieldAt (V : PackPred) (i : qbar →+* PadicAlgCl p) :
    genSet V i ⊆ (fieldAt V p : Set _) := by
  intro x hx
  have h : adjoin ℚ (⋃ j, genSet V j) ≤ fieldAt V p := le_sup_right
  exact h (subset_adjoin _ _ (Set.mem_iUnion.mpr ⟨i,hx⟩))

lemma IsGen.mem {P : Pack n} {x : n → PadicAlgCl p}
    (hx : IsGen i P x) (hP : V P) (j : n) : x j ∈ fieldAt V p :=
  genSet_subset_fieldAt V i ⟨n, _, _, P, x, hP, hx, j, rfl⟩

lemma fieldAt_le {K : IntermediateField ℚ (PadicAlgCl p)}
    (hk : algebraicClosure ℚ _ ≤ K)
    (h : ∀ {n : Type} [DecidableEq n] [Fintype n] (P : Pack n), V P →
      ∀ i x, IsGen i P x → ∀ j, x j ∈ K) :
    fieldAt V p ≤ K := by
  refine sup_le hk (adjoin_le_iff.mpr (Set.iUnion_subset fun i => ?_))
  rintro _ ⟨n, _, _, P, x, hP, hx, j, rfl⟩
  exact h P hP i x hx j

lemma fieldAt_mono (h : V ≤ W) :
    fieldAt V p ≤ fieldAt W p :=
  fieldAt_le (algebraic_le_fieldAt W p) fun P hP _ _ hx => hx.mem (h _ _ _ P hP)

lemma fieldAt_stable (V : PackPred)
    (σ : PadicAlgCl p →+* PadicAlgCl p) (hσ : Isometry σ) {x} (hx : x ∈ fieldAt V p) :
    σ x ∈ fieldAt V p := by
  suffices fieldAt V p ≤ (fieldAt V p).comap σ.toRatAlgHom from this hx
  apply fieldAt_le
  · rw [← IntermediateField.map_le_iff_le_comap]
    exact le_trans (algebraicClosure.map_le_of_algHom _) (algebraic_le_fieldAt V p)
  · intro n _ _ P hP i x hx j
    exact (hx.comp_isometry σ hσ).mem hP j

lemma fieldAt_eq
    (h : ∀ {n : Type} [DecidableEq n] [Fintype n] (P : Pack n), V P →
      ∀ τ, V (P.twist τ))
    (i : qbar →+* PadicAlgCl p) :
    fieldAt V p = adjoin ℚ (Set.range i ∪ genSet V i) := by
  rw [range_qbar]
  apply le_antisymm
  · apply fieldAt_le
    · intro _ hx
      exact subset_adjoin _ _ (.inl hx)
    · intro n _ _ P hP j x hx k
      obtain ⟨τ, rfl⟩ := through_qbar i j
      exact subset_adjoin _ _ (.inr ⟨n, _, _, _, x, h P hP τ, hx.twist τ, k, rfl⟩)
  · exact adjoin_le_iff.mpr (Set.union_subset (algebraic_le_fieldAt V p) (genSet_subset_fieldAt V i))

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic
