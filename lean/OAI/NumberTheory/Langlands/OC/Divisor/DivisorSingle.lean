module

public import OAI.NumberTheory.Langlands.OC.Divisor.DivisorBasic
import OAI.NumberTheory.Langlands.OC.TameBasic

/-!
# Single-place divisors

The coefficient at any one fixed place gives a band projection onto a copy of ℝ.
Of course these coefficients do not determine divisors; places may vary with the index.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

namespace Divisor

variable {s : Scale} {F : LField} {m n : Divisor s F} {d e : Raw s F}


variable (v : Place F)

/-! ### Rounding -/

private def step (v : Place F) :=
  Real.log (v.abv v.exists_one_lt_abv.choose)

private lemma step_pos : 0 < step v :=
  Real.log_pos v.exists_one_lt_abv.choose_spec

private lemma ceil_bounds (N : ℕ) (hN : 0 < N) (t : ℝ) :
    t ≤ ceil v N t ∧ ceil v N t ≤ t + step v / N := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  cases v with
  | infinite w =>
    exact ⟨le_rfl, le_add_of_nonneg_right (div_nonneg (step_pos _).le hN'.le)⟩
  | finite w =>
    let r := step w.toPlace
    have hr : 0 < r := step_pos _
    change t ≤ (⌈t*N/r⌉ : ℤ) * r / N ∧ (⌈t*N/r⌉ : ℤ) * r / N ≤ t + r / N
    constructor
    · rw [le_div_iff₀ hN', ← div_le_iff₀ hr]
      exact Int.le_ceil _
    · rw [div_le_iff₀ hN', add_mul, div_mul_cancel₀ _ hN'.ne', ← le_div_iff₀ hr,
        add_div, div_self hr.ne']
      exact (Int.ceil_lt_add_one _).le

lemma le_ceil {N} (hN : 0 < N) (t : ℝ) : t ≤ ceil v N t := (ceil_bounds v N hN t).1

lemma tendsto_ceil {a : s.ι → ℝ} {t : ℝ} (h : Tendsto a s.U (𝓝 t)) :
    Tendsto (fun i ↦ ceil v (s.K i) (a i)) s.U (𝓝 t) := by
  have h' := h.add (s.grows_cast_K.const_div_atTop (step v))
  rw [add_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h h'
    (fun i ↦ le_ceil v (s.K_pos i) _) (fun i ↦ (ceil_bounds v _ (s.K_pos i) _).2)

lemma ceil_value (w : FinPlace F) {N} (hN : 0 < N) (t : ℝ) :
    ∃ x : F, w.toPlace.abv x = Real.exp (ceil w.toPlace N t * N) := by
  let v := w.toPlace
  let x := v.exists_one_lt_abv.choose
  let k := ⌈(t * (N : ℕ)) / step v⌉
  have hx : 0 < v.abv x := zero_lt_one.trans v.exists_one_lt_abv.choose_spec
  refine ⟨x ^ k, ?_⟩
  change v.abv _ = Real.exp ((k : ℝ) * Real.log (v.abv x) / N * N)
  rw [map_zpow₀, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne'), ← Real.log_zpow,
      Real.exp_log (zpow_pos hx k)]

@[simp] lemma singleRaw_here (s : Scale) (t : ℝ) (i) :
    singleRaw s v t i v = ceil v (s.K i) t := by simp [singleRaw]

lemma singleRaw_there (s : Scale) (t : ℝ) (i) (w) (h : w ≠ v) :
    singleRaw s v t i w = 0 := by simp [singleRaw,h]

/-! ### Fixed finite support -/

lemma tendsto_total_finite (S : Finset (Place F)) (a : Point F)
    (ha : ∀ v ∈ S, Tendsto (fun i ↦ d i v) s.U (𝓝 (a v)))
    (hs : ∀ᶠ i in s.U, ∀ v ∉ S, d i v = 0) :
    Tendsto (fun i ↦ total (d i)) s.U (𝓝 (∑ v ∈ S, v.weight * a v)) := by
  apply (tendsto_finsetSum S (fun v h ↦ (ha v h).const_mul v.weight)).congr'
  filter_upwards [hs] with i hi
  exact (tsum_eq_sum (fun v h ↦ by rw [hi v h, mul_zero])).symm

lemma tendsto_total_abs_finite (S : Finset (Place F)) (a : Point F)
    (ha : ∀ v ∈ S, Tendsto (fun i ↦ d i v) s.U (𝓝 (a v)))
    (hs : ∀ᶠ i in s.U, ∀ v ∉ S, d i v = 0) :
    Tendsto (fun i ↦ total |d i|) s.U (𝓝 (∑ v ∈ S, v.weight * |a v|)) :=
  tendsto_total_finite (d := |d|) S |a| (fun v h ↦ (ha v h).abs)
    (hs.mono (fun i hi v h ↦ by simp [hi v h]))

lemma Rep.finite (hm : Rep m d) (S : Finset (Place F))
    (he : ∀ᶠ i in s.U, Raster (s.K i) (e i))
    (hs : ∀ᶠ i in s.U, ∀ v ∉ S, e i v = d i v)
    (ht : ∀ v ∈ S, Tendsto (fun i ↦ e i v) s.U (𝓝 (m.coeff v))) : Rep m e := by
  have h : Rep 0 (e + -d) := by
    apply rep_zero
    · filter_upwards [he,hm.valid.raster] with i hi hi'
      exact hi.add hi'.neg
    · have h := tendsto_total_abs_finite (d := e + -d) S 0 (fun v hv ↦ by
        simpa only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply,
          add_neg_cancel] using (ht v hv).add (hm.coeff v).neg)
        (hs.mono (fun i hi v hv ↦ by simp [hi v hv]))
      simpa using h
  simpa using h.add hm

lemma Raster.finite_edit {N : ℕ} {a b : Point F} (ha : Raster N a)
    (S : Finset (Place F)) (hs : ∀ v ∉ S, b v = a v)
    (hb : ∀ v : FinPlace F, v.toPlace ∈ S →
      ∃ x : F, v.toPlace.abv x = Real.exp (b v.toPlace * N)) :
    Raster N b := by
  refine ⟨(ha.finite.union S.finite_toSet).subset ?_, fun v ↦ ?_⟩
  · intro v hv
    by_cases h : v ∈ S
    · exact .inr h
    · exact .inl (show a v ≠ 0 by rw [← hs v h]; exact hv)
  · by_cases h : v.toPlace ∈ S
    · exact hb v h
    · rw [hs v.toPlace h]
      exact ha.values v

lemma raster_singleRaw (s : Scale) (t : ℝ) (i) : Raster (s.K i) (singleRaw s v t i) := by
  refine Raster.zero.finite_edit {v} (fun w h ↦ singleRaw_there v s t i w (by simpa using h)) ?_
  intro w h
  rw [← Finset.mem_singleton.mp h, singleRaw_here]
  exact ceil_value w (s.K_pos i) t

lemma tendsto_singleRaw (s : Scale) (t : ℝ) :
    Tendsto (fun i ↦ singleRaw s v t i v) s.U (𝓝 t) := by
  simp only [singleRaw_here]
  exact tendsto_ceil v tendsto_const_nhds

lemma rep_single (s : Scale) (v : Place F) (t : ℝ) :
    Rep (single s v t) (singleRaw s v t) :=
  (valid_of_tendsto (.of_forall <| raster_singleRaw v s t)
    (tendsto_total_abs_finite {v} (fun _ ↦ t) (by
      simpa only [Finset.mem_singleton, forall_eq] using tendsto_singleRaw v s t)
      (.of_forall fun i w h ↦ singleRaw_there v s t i w (by simpa using h)))).isRep

@[simp] lemma coeff_single (s : Scale) (v : Place F) (t : ℝ) :
    (single s v t).coeff v = t :=
  tendsto_nhds_unique ((rep_single s v t).coeff v) (tendsto_singleRaw ..)

lemma coeff_single_ne {w : Place F} (h : w ≠ v) (t : ℝ) :
    (single s v t).coeff w = 0 :=
  tendsto_nhds_unique ((rep_single s v t).coeff w)
    (tendsto_const_nhds.congr fun i ↦ (singleRaw_there v s t i w h).symm)

@[simp] lemma deg_single (s : Scale) (v : Place F) (t : ℝ) :
    (single s v t).deg = v.weight * t := by
  apply tendsto_nhds_unique (rep_single s v t).deg
  exact ((tendsto_singleRaw v s t).const_mul _).congr fun i ↦
    (total_at v (singleRaw_there v s t i)).symm

/-- Any representative supported on v describes the corresponding single. -/
lemma rep_at {t : ℝ} (hr : ∀ᶠ i in s.U, Raster (s.K i) (d i))
    (ht : Tendsto (fun i ↦ d i v) s.U (𝓝 t))
    (hz : ∀ᶠ i in s.U, ∀ w ≠ v, d i w = 0) :
    Rep (single s v t) d := by
  refine (rep_single s v t).finite {v} hr (hz.mono ?_) ?_
  · intro i hi w hw
    have h : w ≠ v := by simpa using hw
    rw [hi _ h,singleRaw_there _ _ _ _ _ h]
  · simpa only [Finset.mem_singleton, forall_eq, coeff_single]

lemma Rep.eq_single (hm : Rep m d) {t : ℝ} (hc : m.coeff v = t)
    (hz : ∀ᶠ i in s.U, ∀ w ≠ v, d i w = 0) : m = single s v t :=
  hm.unique (rep_at v hm.valid.raster (hc ▸ hm.coeff v) hz)

/-! ### Algebra -/

@[simp] lemma single_zero (s : Scale) (v : Place F) : single s v 0 = 0 :=
  (Rep.zero.eq_single v (coeff_zero _) (.of_forall fun _ _ _ ↦ rfl)).symm

@[simp] lemma single_add (s : Scale) (v : Place F) (a b : ℝ) :
    single s v (a+b) = single s v a + single s v b := by
  refine (((rep_single s v a).add (rep_single s v b)).eq_single v (by simp) ?_).symm
  exact .of_forall fun i w h ↦ by simp [singleRaw,h]

@[expose] def singleHom (s : Scale) (v : Place F) : ℝ →+ Divisor s F where
  toFun := single s v
  map_zero' := single_zero ..
  map_add' := single_add s v

@[simp] lemma single_neg (s : Scale) (v : Place F) (a : ℝ) :
    single s v (-a) = - single s v a :=
  map_neg (singleHom s v) _

@[simp] lemma single_sub (s : Scale) (v : Place F) (a b : ℝ) :
    single s v (a-b) = single s v a - single s v b :=
  map_sub (singleHom s v) _ _

@[simp] lemma single_nonneg {a : ℝ} : 0 ≤ single s v a ↔ 0 ≤ a := by
  refine ⟨fun h ↦ by simpa using coeff_nonneg v h, fun h ↦ ?_⟩
  apply Rep.zero.le (rep_single s v a)
  refine .of_forall fun i w ↦ ?_
  change 0 ≤ singleRaw _ _ _ _ _
  by_cases hw : w = v
  · rw [hw,singleRaw_here]
    exact h.trans (le_ceil _ (s.K_pos i) _)
  · rw [singleRaw_there _ _ _ _ _ hw]

@[simp] lemma single_le_single {a b : ℝ} :
    single s v a ≤ single s v b ↔ a ≤ b := by
  rw [← sub_nonneg,← single_sub,single_nonneg,sub_nonneg]

/-- Any divisor sandwiched between singles is a single. -/
lemma eq_single {a b : ℝ} (ha : single s v a ≤ m) (hb : m ≤ single s v b) :
    m = single s v (m.coeff v) := by
  have h := (rep_single s v a).sup (m.isRep.inf (rep_single s v b))
  rw [inf_of_le_left hb,sup_of_le_right ha] at h
  refine h.eq_single v rfl (.of_forall fun i w h ↦ ?_)
  simp only [Pi.sup_apply, Pi.inf_apply, singleRaw_there _ _ _ _ _ h]
  exact sup_eq_left.mpr inf_le_right

lemma single_inf (hm : 0 ≤ m) (a : ℝ) :
    single s v a ⊓ m = single s v (a ⊓ m.coeff v) := by
  have h : single s v (a ⊓ 0) ≤ single s v a ⊓ m :=
    le_inf ((single_le_single _).mpr inf_le_left)
      (((single_le_single _).mpr inf_le_right).trans (by simpa using hm))
  simpa only [coeff_inf,coeff_single] using eq_single v h inf_le_left

lemma single_le (hm : 0 ≤ m) {a : ℝ} : single s v a ≤ m ↔ a ≤ m.coeff v := by
  refine ⟨fun h ↦ by simpa using coeff_mono v h, fun h ↦ ?_⟩
  rw [← inf_eq_left, single_inf v hm,inf_of_le_left h]

lemma single_inf_zero (hm : 0 ≤ m) (hc : m.coeff v = 0) {a : ℝ} (ha : 0 ≤ a) :
    single s v a ⊓ m = 0 := by rw [single_inf v hm,hc,inf_of_le_right ha,single_zero]

/-! ### Finite sums -/

lemma rep_sum {ι : Type*} (S : Finset ι) {f : ι → Divisor s F} {g : ι → Raw s F}
    (h : ∀ i ∈ S, Rep (f i) (g i)) : Rep (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

variable (s) (S : Finset (Place F)) (a : Point F)

lemma coeff_sum_single (hv : v ∈ S) : (∑ w ∈ S, single s w (a w)).coeff v = a v := by
  rw [coeff_sum,Finset.sum_eq_single_of_mem v hv,coeff_single]
  exact fun w _ h ↦ coeff_single_ne w h.symm _

lemma sum_single_rep :
    ∃ d, Rep (∑ v ∈ S, single s v (a v)) d ∧ ∀ i v, v ∉ S → d i v = 0 := by
  refine ⟨_, rep_sum S (fun v _ ↦ rep_single s v (a v)), fun i v hv ↦ ?_⟩
  rw [Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun w hw ↦ singleRaw_there _ _ _ _ _ (by rintro rfl; contradiction)

variable {s}

lemma Rep.eq_sum_single (hm : Rep m d) (hc : ∀ v ∈ S, m.coeff v = a v)
    (hz : ∀ᶠ i in s.U, ∀ v ∉ S, d i v = 0) : m = ∑ v ∈ S, single s v (a v) := by
  obtain ⟨e,he,he'⟩ := sum_single_rep s S a
  refine hm.unique (he.finite S hm.valid.raster (hz.mono ?_) ?_)
  · intro i hi v hv
    rw [hi v hv, he' i v hv]
  · intro v hv
    rw [coeff_sum_single _ _ _ _ hv, ← hc v hv]
    exact hm.coeff v

lemma sum_single_le (hm : 0 ≤ m) :
    ∑ v ∈ S, single s v (a v) ≤ m ↔ ∀ v ∈ S, a v ≤ m.coeff v := by
  constructor
  · intro h v hv
    simpa only [coeff_sum_single s v S a hv] using coeff_mono v h
  intro h
  obtain ⟨e,he,he'⟩ := sum_single_rep s S a
  obtain ⟨d,hd,hd'⟩ := exists_nonneg hm
  rw [← inf_eq_left]
  refine (he.inf hd).eq_sum_single S a ?_ (.of_forall fun i v hv ↦ ?_)
  · intro v hv
    rw [coeff_inf, coeff_sum_single _ _ _ _ hv, inf_of_le_left (h v hv)]
  · rw [Pi.inf_apply, Pi.inf_apply, he' i v hv]
    exact inf_of_le_left (hd' i v)

end Divisor

end OAI.NumberTheory.Langlands.OC
