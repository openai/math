module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Results
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Mag
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.IntegerHeight
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws

/-! # Heights for systems of tests

Line costs as heights for adelic gauges; comparisons and functoriality.
Includes naturality of the stable hull.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

open Gauge

namespace Marks
variable (S)

/-- Extend by zero at unmarked places. -/
def fill (f : S → ℝ) (v : Place K) : ℝ :=
  if h : v ∈ S then f ⟨v,h⟩ else 0

@[simp] lemma fill_val (f : S → ℝ) (v : S) : S.fill f v.val = f v :=
  dite_eq_left v.property

lemma fill_zero (f : S → ℝ) {v : Place K} (hv : v ∉ S) : S.fill f v = 0 :=
  dite_eq_right hv

lemma eventually_out : ∀ᶠ v : Place K in cofinite, v ∉ S := by
  simpa [Filter.eventually_cofinite] using S.finite_set

lemma light_fill (f : S → ℝ) : Light (S.fill f) :=
  light_iff_eventually.mpr (S.eventually_out.mono (fun _ => S.fill_zero f))

lemma mean_eq_sum {f : Place K → ℝ} (h : ∀ v ∉ S, f v = 0) :
    mean f = ∑ v : S, v.val.weight * f v.val := by
  have hl : Light f := light_iff_eventually.mpr (S.eventually_out.mono h)
  rw [← hl.hasSum.tsum_eq, ← tsum_subtype_eq_of_support_subset (s := {v | v ∈ S})]
  · change (∑' v : S, v.val.weight * f v.val) = _
    rw [tsum_fintype]
  · intro v hv
    by_contra hvs
    exact hv (by dsimp; rw [h v hvs, mul_zero])

lemma mean_fill (f : S → ℝ) :
    mean (S.fill f) = ∑ v : S, v.val.weight * f v := by
  rw [S.mean_eq_sum (fun _ => S.fill_zero f)]
  simp_rw [S.fill_val]

def mass : ℝ := ∑ v : S, v.val.weight

lemma mass_nonneg : 0 ≤ S.mass :=
  Finset.sum_nonneg (fun v _ => v.val.weight_pos.le)

lemma mean_fill_const (c : ℝ) :
    mean (S.fill (fun _ => c)) = S.mass * c := by
  rw [mean_fill, mass, Finset.sum_mul]

end Marks

lemma good_supNormAt [Finite d] : Good (supNormAt (K := K) (d := d)) := good_sup

lemma hasMean_projHt [Finite d] (x : d → K) :
    HasMean (fun v => log (supNormAt v x)) (projHt x) :=
  good_supNormAt.hasMean_height x

lemma Tests.Spans.isGauge {V : Type} [AddCommGroup V] [Module K V] {v : Place K}
    {A : Tests K v.Completion V} (h : A.Spans) (t : ℝ) :
    IsGauge v (A.mag t) where
  nonneg := A.mag_nonneg t
  add_le := A.mag_add_le t
  smul a x := by rw [Tests.mag_smul, Place.norm_algebraMap, abv_place]
  nonarch hv := A.mag_nonarch t ((isSeminorm_completion v).nonarch hv)
  bound f := by
    obtain ⟨C,hC⟩ := h.bound t ((Algebra.linearMap K v.Completion).comp f)
    refine ⟨exp C, fun x => ?_⟩
    rw [abv_place, ← Place.norm_algebraMap]
    exact hC x

namespace TestSystem

variable (A : TestSystem S d) (t : ℝ)

lemma mag_marked (v : S) : A.mag t v.val = (A.test v).mag t := by
  ext
  rw [mag, dite_eq_left v.property]

lemma mag_unmarked {v : Place K} (hv : v ∉ S) : A.mag t v = supNormAt v := by
  ext
  rw [mag, dite_eq_right hv]

lemma mag_eq_test {v : Place K} (hv : v ∈ S) :
    A.mag t v = (A.test ⟨v,hv⟩).mag t :=
  A.mag_marked t ⟨v,hv⟩

variable [Finite d]

lemma good : Good (A.mag t) :=
  good_of_eventuallyEq (fun v => by
    by_cases hv : v ∈ S
    · rw [A.mag_eq_test t hv]
      exact (A.spans ⟨v,hv⟩).isGauge t
    · rw [A.mag_unmarked t hv]
      exact isGauge_sup v) good_supNormAt
    (S.eventually_out.mono fun _ hv => A.mag_unmarked t hv)

lemma mag_nonneg (v) (x) : 0 ≤ A.mag t v x := (A.good t).nonneg ..
lemma mag_pos (v) {x} (hx : x ≠ 0) : 0 < A.mag t v x := (A.good t).pos v hx

lemma mag_zero (v) : A.mag t v 0 = 0 := (A.good t).map_zero _

lemma mag_smul (v) (c : K) (x) : A.mag t v (c • x) = v.abv c * A.mag t v x :=
  (A.good t).smul v c x

lemma hasMean_ht (x) : HasMean (fun v => log (A.mag t v x)) (A.ht t x) :=
  (A.good t).hasMean_height x

lemma ht_smul {c : K} (hc : c ≠ 0) (x) : A.ht t (c • x) = A.ht t x :=
  (A.good t).height_smul hc x

lemma ht_zero : A.ht t 0 = 0 := (A.good t).height_zero

lemma ht_sub_projHt (x) :
    A.ht t x - projHt x =
      ∑ v : S, v.val.weight *
        (log ((A.test v).mag t x) - log (supNormAt v.val x)) := by
  rw [← ((A.hasMean_ht t x).sub (hasMean_projHt x)).eq, S.mean_eq_sum]
  · simp_rw [mag_marked]
  · intro v hv
    rw [A.mag_unmarked t hv, sub_self]

lemma ht_sub_ht (B : TestSystem S d) (u : ℝ) (x) :
    A.ht t x - B.ht u x =
      ∑ v : S, v.val.weight *
        (log ((A.test v).mag t x) - log ((B.test v).mag u x)) := by
  rw [← ((A.hasMean_ht t x).sub (B.hasMean_ht u x)).eq, S.mean_eq_sum]
  · simp_rw [mag_marked]
  · intro v hv
    rw [A.mag_unmarked t hv, B.mag_unmarked u hv, sub_self]

lemma ht_le_of_marked {A B : TestSystem S d} {t u : ℝ} {x} (hx : x ≠ 0)
    {C : S → ℝ} (h : ∀ v, (A.test v).mag t x ≤ exp (C v) * (B.test v).mag u x) :
    A.ht t x ≤ B.ht u x + ∑ v : S, v.val.weight * C v := by
  rw [← sub_le_iff_le_add', ht_sub_ht]
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ v.val.weight_pos.le
  rw [sub_le_iff_le_add, ← log_exp (C v),
    ← log_mul (exp_ne_zero _) ((B.spans v).mag_pos u hx).ne']
  exact log_le_log ((A.spans v).mag_pos t hx) (h v)

/-- Uniform Lipschitz estimate in time. -/
lemma ht_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t u : ℝ) (x),
    A.ht t x ≤ A.ht u x + C * |t - u| := by
  choose c hc h using fun v => (A.test v).mag_lip
  let C := ∑ v : S, v.val.weight * c v
  have hC : 0 ≤ C := Finset.sum_nonneg (fun v _ => mul_nonneg v.val.weight_pos.le (hc v))
  refine ⟨C,hC,fun t u x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, ht_zero, ht_zero, zero_add]
    exact mul_nonneg hC (abs_nonneg _)
  unfold C
  rw [Finset.sum_mul]
  simp_rw [mul_assoc]
  exact ht_le_of_marked hx fun v => h v t u x

lemma ht_compare (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |A.ht t x - projHt x| ≤ C := by
  obtain ⟨E,hE,he⟩ := (A.good t).bound_map good_supNormAt LinearMap.id
  obtain ⟨F,hF,hf⟩ := good_supNormAt.bound_map (A.good t) LinearMap.id
  refine ⟨max (max (mean E) (mean F)) 0, le_max_right .., fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, ht_zero, projHt_zero, sub_self, abs_zero]
    exact le_max_right ..
  apply le_sup_of_le_left
  rw [abs_sub_le_iff]
  constructor
  · exact le_trans (sub_le_iff_le_add'.mpr
      ((A.good t).height_le_add good_supNormAt hF hx (fun v => hf v x))) (le_max_right ..)
  · exact le_trans (sub_le_iff_le_add'.mpr
      (good_supNormAt.height_le_add (A.good t) hE hx (fun v => he v x))) (le_max_left ..)

/-- Comparison to ordinary height; uniform linear-in-time loss. -/
lemma ht_compare_linear :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ x, |A.ht t x - projHt x| ≤ C * t := by
  obtain ⟨C,hC,h⟩ := A.ht_lip
  obtain ⟨D,hD,g⟩ := A.ht_compare 0
  refine ⟨C + D, add_nonneg hC hD, fun t ht x => ?_⟩
  rw [add_mul]
  refine (abs_sub_le _ (A.ht 0 x) _).trans
    (add_le_add ?_ ((g x).trans (le_mul_of_one_le_right hD ht)))
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  have ht' : |t| = t := abs_of_nonneg (zero_le_one.trans ht)
  constructor
  · simpa only [sub_zero, ht'] using h t 0 x
  · simpa only [zero_sub, abs_neg, ht'] using h 0 t x

/-! ## Functoriality -/

variable [Finite e]

/-- Local uniform comparisons at marked places imply global
uniform comparison on points related by a fixed linear map.
Works also with comparisons on subspaces only (e.g. partial inverse). -/
lemma ht_map_le (B : TestSystem S e) (f : (d → K) →ₗ[K] (e → K))
    (p : ℝ → (d → K) → Prop)
    (h : ∀ v, ∃ C : ℝ, ∀ t x, p t x →
      (B.test v).mag t (f x) ≤ exp C * (A.test v).mag t x) :
    ∃ C : ℝ, ∀ t x, p t x → f x ≠ 0 → B.ht t (f x) ≤ A.ht t x + C := by
  obtain ⟨E,hE,he⟩ := good_supNormAt.bound_map good_supNormAt f
  choose c hc using h
  let F (v : Place K) := if hv : v ∈ S then c ⟨v,hv⟩ else E v
  have hF : Light F := by
    rw [light_iff_eventually]
    filter_upwards [hE.eventually, S.eventually_out] with v he hv
    simp [F, hv, he]
  refine ⟨mean F, fun t x hp hx => (B.good t).height_le_add (A.good t) hF hx fun v => ?_⟩
  unfold F
  split_ifs with hv
  · rw [A.mag_eq_test t hv, B.mag_eq_test t hv]
    exact hc _ _ _ hp
  · rw [A.mag_unmarked t hv, B.mag_unmarked t hv]
    exact he v x

variable {A} {B : TestSystem S e} {f : (d → K) →ₗ[K] (e → K)}

lemma Pulls.ht_le (h : A.Pulls B f) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x, f x ≠ 0 → B.ht t (f x) ≤ A.ht t x + C := by
  obtain ⟨C,hC⟩ := A.ht_map_le B f (fun t _ => 0 ≤ t) (fun v =>
    ((h v).mag_bound).imp fun _ hc t x ht => hc t ht x)
  exact ⟨C, fun t ht x => hC t x ht⟩

section
omit [Finite d] [Finite e]
variable {t}

lemma mem_low {x} {r} (h : A.ht t x ≤ r) : x ∈ A.low t r :=
  Submodule.subset_span h

lemma low_le {W : Submodule K (d → K)} {r} (h : ∀ x, x ≠ 0 → A.ht t x ≤ r → x ∈ W) :
    A.low t r ≤ W := by
  rw [low, Submodule.span_le]
  intro x hx
  by_cases hx' : x = 0
  · rw [hx']
    exact W.zero_mem
  · exact h x hx' hx

lemma low_map_le {W : Submodule K (e → K)} {r}
    (h : ∀ x, f x ≠ 0 → A.ht t x ≤ r → f x ∈ W) :
    (A.low t r).map f ≤ W := by
  refine Submodule.map_le_iff_le_comap.mpr (low_le fun x _ hx => ?_)
  change f x ∈ W
  by_cases hfx : f x = 0
  · rw [hfx]
    exact W.zero_mem
  · exact h x hfx hx

lemma low_mono (A : TestSystem S d) (t) : Monotone (A.low t) :=
  fun _ _ h => low_le fun _ _ hx => mem_low (hx.trans h)

end

end TestSystem

lemma eventually_add_lt_slope {a b : ℝ} (h : a < b) (C : ℝ) :
    ∀ᶠ t in atTop, a * t + C < b * t := by
  filter_upwards [eventually_gt_atTop (C / (b - a))] with t ht
  rw [div_lt_iff₀' (sub_pos.mpr h), sub_mul, lt_sub_iff_add_lt'] at ht
  exact ht

namespace TestSystem

variable {A : TestSystem S d} {B : TestSystem S e} {f : (d → K) →ₗ[K] (e → K)}
  {U : Submodule K (d → K)} {V : Submodule K (e → K)} {s : ℝ}

/-- On the right of s, agreement in a small interval. -/
lemma StableHull.agrees (h : A.StableHull s U) :
    ∃ b > s, ∀ a ∈ Set.Ioc s b, ∀ᶠ t in atTop, A.low t (a * t) = U := by
  obtain ⟨δ,hδ,hup⟩ := h.upper
  refine ⟨s + δ, lt_add_of_pos_right _ hδ, fun a ha => ?_⟩
  filter_upwards [hup, h.lower a ha.1, eventually_ge_atTop (0:ℝ)] with t hup hlow ht
  exact le_antisymm ((A.low_mono t (mul_le_mul_of_nonneg_right ha.2 ht)).trans hup) hlow

lemma stableHull_of_agrees {b} (hb : s < b)
    (h : ∀ a ∈ Set.Ioc s b, ∀ᶠ t in atTop, A.low t (a * t) = U) :
    A.StableHull s U where
  upper := by
    refine ⟨b - s, sub_pos.mpr hb, ?_⟩
    rw [add_sub_cancel]
    exact (h b ⟨hb,le_rfl⟩).mono fun _ he => he.le
  lower a ha := by
    filter_upwards [h (min a b) ⟨lt_min ha hb,min_le_right ..⟩,
      eventually_ge_atTop (0:ℝ)] with t he ht
    exact he.ge.trans (A.low_mono t (mul_le_mul_of_nonneg_right (min_le_left ..) ht))

lemma StableHull.mono {r} {W : Submodule K (d → K)}
    (h : A.StableHull s U) (h' : A.StableHull r W) (hsr : s ≤ r) :
    U ≤ W := by
  obtain ⟨δ,hδ,hu⟩ := h'.upper
  obtain ⟨_,hl,hu'⟩ := ((h.lower _ (hsr.trans_lt (lt_add_of_pos_right _ hδ))).and hu).exists
  exact hl.trans hu'

lemma StableHull.unique {W : Submodule K (d → K)}
    (h : A.StableHull s U) (h' : A.StableHull s W) :
    U = W := le_antisymm (h.mono h' le_rfl) (h'.mono h le_rfl)

variable [Finite d] [Finite e]

lemma Pulls.eventually_map_low (h : A.Pulls B f) {a b : ℝ} (hab : a < b) :
    ∀ᶠ t in atTop, (A.low t (a * t)).map f ≤ B.low t (b * t) := by
  obtain ⟨C,hC⟩ := h.ht_le
  filter_upwards [eventually_add_lt_slope hab C, eventually_ge_atTop (0:ℝ)] with t he ht
  exact low_map_le fun x hx hlt =>
    mem_low ((hC t ht x hx).trans ((by gcongr : A.ht t x + C ≤ a * t + C).trans he.le))

lemma StableHull.natural (h : A.StableHull s U) (h' : B.StableHull s V)
    (hf : A.Pulls B f) : U.map f ≤ V := by
  obtain ⟨δ,hδ,hu⟩ := h'.upper
  obtain ⟨a,hsa,ha⟩ := exists_between (lt_add_of_pos_right s hδ)
  obtain ⟨_,hl,hm,hr⟩ :=
    ((h.lower a hsa).and ((hf.eventually_map_low ha).and hu)).exists
  exact (Submodule.map_mono hl).trans (hm.trans hr)

lemma StableHull.retract (h : B.StableHull s V)
    (f : (d → K) →ₗ[K] (e → K)) (g : (e → K) →ₗ[K] (d → K))
    (hr : g.comp f = LinearMap.id) (hf : A.Pulls B f) (hg : B.Pulls A g) :
    A.StableHull s (V.map g) where
  upper := by
    obtain ⟨δ,hδ,hu⟩ := h.upper
    obtain ⟨ε,hε,hlt⟩ := exists_between hδ
    have ha : s + ε < s + δ := by gcongr
    refine ⟨ε,hε,?_⟩
    filter_upwards [hf.eventually_map_low ha, hu] with t hm hu
    have hle := Submodule.map_mono (f := g) (hm.trans hu)
    rwa [← Submodule.map_comp, hr, Submodule.map_id] at hle
  lower a ha := by
    obtain ⟨b,hsb,hba⟩ := exists_between ha
    filter_upwards [h.lower b hsb, hg.eventually_map_low hba] with t hl hm
    exact (Submodule.map_mono hl).trans hm

end TestSystem

/-- A bit of slack in simultaneous cost and row perturbations. -/
lemma Marks.exists_slack (S : Marks K) {a b : ℝ} (h : a < b) :
    ∃ δ : ℝ, 0 < δ ∧ a + δ + S.mass * δ < b := by
  have hc : 0 < 1 + S.mass := add_pos_of_pos_of_nonneg one_pos S.mass_nonneg
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (div_pos (sub_pos.mpr h) hc)
  rw [lt_div_iff₀' hc, add_mul, one_mul, lt_sub_iff_add_lt', ← add_assoc] at hδ'
  exact ⟨δ,hδ,hδ'⟩

namespace TestSystem

/-- Multiply row bounds by exp (p * t), individually. -/
def perturb (A : TestSystem S d) (p : ∀ v, (A.test v).ι → ℝ) :
    TestSystem S d where
  test v := { A.test v with wt := (A.test v).wt - p v }
  spans v := A.spans v

variable {A : TestSystem S d} {p : ∀ v, (A.test v).ι → ℝ}

lemma perturb_mag {δ} (hp : ∀ v j, p v j ≤ δ)
    {t} (ht : 0 ≤ t) (v) (x) :
    (A.test v).mag t x ≤ exp (δ * t) * ((A.perturb p).test v).mag t x := by
  refine Tests.mag_le (mul_nonneg (exp_pos _).le (Tests.mag_nonneg ..)) fun j => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (((A.perturb p).test v).le_mag t j x) (exp_pos _).le)
  rw [← mul_assoc, ← exp_add, ← add_mul]
  have hj : (A.test v).wt j ≤ δ + ((A.perturb p).test v).wt j := by
    change _ ≤ δ + ((A.test v).wt j - p v j)
    linarith [hp v j]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj ht))
    (norm_nonneg _)

variable [Finite d]

lemma perturb_ht {δ} (hp : ∀ v j, p v j ≤ δ)
    {t} (ht : 0 ≤ t) {x} (hx : x ≠ 0) :
    A.ht t x ≤ (A.perturb p).ht t x + S.mass * δ * t := by
  rw [mul_assoc, Marks.mass, Finset.sum_mul]
  exact ht_le_of_marked hx (fun v => perturb_mag hp ht v x)

/-- Explicit containment for perturbed line costs; dictionary
for the perturbation clause of prop:adelic-count. -/
lemma StableHull.perturbed {s U} (h : A.StableHull s U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in atTop, ∀ p : ∀ v, (A.test v).ι → ℝ,
      (∀ v j, p v j ≤ δ) → (A.perturb p).low t ((s + δ) * t) ≤ U := by
  obtain ⟨ε,hε,hu⟩ := h.upper
  obtain ⟨δ,hδ,hsl⟩ := S.exists_slack (lt_add_of_pos_right s hε)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hu, eventually_ge_atTop (0:ℝ)] with t hu ht p hp
  refine low_le fun x hx hle => hu (mem_low ((perturb_ht hp ht hx).trans ?_))
  refine le_trans (add_le_add hle le_rfl) ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hsl.le ht

end TestSystem
end OAI.NumberTheory.Transcendence.CurvePeriods
