module

public import OAI.NumberTheory.Transcendence.Arith.Gauge.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
/-!
# Basic gauge calculus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*}

/-! ## Archimedean losses -/

lemma arch_eq {v : P} (h : IsArch v) (c : ℝ) : arch v c = c := ite_eq_left h

lemma arch_eq_zero {v : P} (h : ¬IsArch v) (c : ℝ) : arch v c = 0 := ite_eq_right h

@[simp] lemma arch_zero (v : P) : arch v 0 = 0 := by simp [arch]

lemma arch_add (v : P) (a b : ℝ) : arch v (a + b) = arch v a + arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]

lemma arch_neg (v : P) (a : ℝ) : arch v (-a) = - arch v a := by
  by_cases h : IsArch v <;> simp [arch, h]

lemma arch_sub (v : P) (a b : ℝ) : arch v (a - b) = arch v a - arch v b := by
  rw [sub_eq_add_neg, arch_add, arch_neg, ← sub_eq_add_neg]

lemma arch_const_mul (v : P) (a b : ℝ) : arch v (a * b) = a * arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]

@[gcongr] lemma arch_mono (v : P) {a b : ℝ} (h : a ≤ b) : arch v a ≤ arch v b := by
  unfold arch
  split <;> [exact h; exact le_rfl]

lemma arch_nonneg (v : P) {a : ℝ} (h : 0 ≤ a) : 0 ≤ arch v a :=
  (arch_zero _).symm.trans_le (arch_mono v h)

/-! ## Light functions -/

export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)

section

variable [Laws P] {f g : P → ℝ}

lemma light_zero : Light (fun _ : P => 0) := by
  simpa using (light_arch (P := P) 0)

lemma Light.mono (hg : Light g) (h : ∀ v, |f v| ≤ |g v|) : Light f :=
  Laws.light_of_le hg h

lemma Light.add (hf : Light f) (hg : Light g) : Light fun v => f v + g v :=
  Laws.light_add hf hg

lemma Light.const_mul (c : ℝ) (hf : Light f) : Light fun v => c * f v :=
  Laws.light_mul c hf

lemma Light.abs (hf : Light f) : Light fun v => |f v| :=
  hf.mono (fun _ => (abs_abs _).le)

lemma Light.neg (hf : Light f) : Light fun v => - f v :=
  hf.mono (fun _ => (abs_neg _).le)

lemma Light.sub (hf : Light f) (hg : Light g) : Light fun v => f v - g v := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma light_squeeze {h : P → ℝ} (hf : Light f) (hg : Light g)
    (hl : ∀ v, f v ≤ h v) (hr : ∀ v, h v ≤ g v) : Light h := by
  apply (hf.abs.add hg.abs).mono
  intro v
  rw [abs_of_nonneg (by positivity : 0 ≤ |f v| + |g v|), abs_le]
  exact ⟨le_trans (by linear_combination abs_nonneg (g v) + neg_le_abs (f v)) (hl v),
    (hr v).trans (by linear_combination abs_nonneg (f v) + le_abs_self (g v))⟩

lemma Light.max (hf : Light f) (hg : Light g) : Light fun v => max (f v) (g v) := by
  refine light_squeeze hf (hf.abs.add hg.abs) (fun _ => le_max_left ..) fun v => ?_
  exact max_le
    ((le_abs_self _).trans <| le_add_of_nonneg_right (abs_nonneg _))
    ((le_abs_self _).trans <| le_add_of_nonneg_left (abs_nonneg _))

lemma mean_zero : mean (fun _ : P => 0) = 0 := by simpa using (mean_arch (P := P) 0)

lemma mean_nonneg (hf : Light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ mean f :=
  mean_zero.symm.trans_le (mean_mono light_zero hf h)

lemma mean_neg (hf : Light f) : mean (fun v => -f v) = -mean f := by
  simpa using mean_mul (-1) hf

lemma mean_sub (hf : Light f) (hg : Light g) :
    mean (fun v => f v - g v) = mean f - mean g := by
  simp only [sub_eq_add_neg]
  rw [mean_add hf hg.neg, mean_neg hg]

end

/-- Handy packaging. -/
structure HasMean (f : P → ℝ) (m : ℝ) : Prop where
  light : Light f
  eq : mean f = m

theorem Light.hasMean {f : P → ℝ} (hf : Light f) : HasMean f (mean f) := ⟨hf, rfl⟩

section

variable [Laws P] {f g : P → ℝ} {a b : ℝ}

theorem HasMean.le (hf : HasMean f a) (hg : HasMean g b)
    (h : ∀ v, f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact mean_mono hf.light hg.light h

theorem hasMean_arch (c : ℝ) : HasMean (fun v : P => arch v c) c :=
  ⟨light_arch c, mean_arch c⟩

theorem hasMean_log (x : K) : HasMean (fun v : P => log (abv v x)) 0 :=
  ⟨light_log _, product_formula _⟩

theorem hasMean_zero : HasMean (fun _ : P => 0) 0 := ⟨light_zero, mean_zero⟩

theorem HasMean.neg (hf : HasMean f a) : HasMean (fun v => -f v) (-a) :=
  ⟨hf.light.neg, by rw [mean_neg hf.light, hf.eq]⟩

theorem HasMean.add (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, by rw [mean_add hf.light hg.light, hf.eq, hg.eq]⟩

theorem HasMean.sub (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v - g v) (a - b) :=
  ⟨hf.light.sub hg.light, by rw [mean_sub hf.light hg.light, hf.eq, hg.eq]⟩

theorem HasMean.const_mul (c : ℝ) (hf : HasMean f a) :
    HasMean (fun v => c * f v) (c * a) :=
  ⟨hf.light.const_mul c, by rw [mean_mul c hf.light, hf.eq]⟩

theorem hasMean_sum {s : Finset ι} {f : ι → P → ℝ} {m : ι → ℝ}
    (h : ∀ i ∈ s, HasMean (f i) (m i)) :
    HasMean (fun v => ∑ i ∈ s, f i v) (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (hasMean_zero (P := P))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih (fun _ hj => h _ (by simp [hj])))

lemma light_sum {s : Finset ι} {f : ι → P → ℝ}
    (h : ∀ i ∈ s, Light (f i)) : Light (fun v => ∑ i ∈ s, f i v) :=
  (hasMean_sum (fun i hi => (h i hi).hasMean)).light

lemma mean_sum {s : Finset ι} {f : ι → P → ℝ}
    (h : ∀ i ∈ s, Light (f i)) :
    mean (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, mean (f i) :=
  (hasMean_sum (fun i hi => (h i hi).hasMean)).eq

lemma exists_light_bound [Finite ι] {f : ι → P → ℝ}
    (h : ∀ i, Light (f i)) :
    ∃ g, Light g ∧ (∀ v, 0 ≤ g v) ∧ ∀ v i, f i v ≤ g v := by
  cases nonempty_fintype ι
  refine ⟨_, light_sum (s := Finset.univ) (fun i _ => (h i).abs),
    fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun v i => ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |f j v|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

end

/-! ## Local seminorms -/

theorem isSeminorm_abv (v : P) : IsSeminorm v (abv v) where
  nonneg := (abv v).nonneg
  add_le := (abv v).add_le
  smul := map_mul (abv v)
  nonarch := System.nonarch v

theorem isSeminorm_zero (v : P) : IsSeminorm v (fun _ : V => 0) where
  nonneg _ := le_rfl
  add_le := by simp
  smul := by simp
  nonarch _ _ _ := le_max_left ..

variable {v : P}

namespace IsSeminorm

variable {g : V → ℝ} (hg : IsSeminorm v g)
include hg

theorem map_zero : g 0 = 0 := by simpa using hg.smul 0 0

theorem map_neg (x : V) : g (-x) = g x := by simpa using hg.smul (-1) x

theorem sub_le (x y : V) : g (x - y) ≤ g x + g y := by
  simpa only [sub_eq_add_neg, hg.map_neg] using hg.add_le x (-y)

theorem comp (f : W →ₗ[K] V) : IsSeminorm v (fun x => g (f x)) where
  nonneg _ := hg.nonneg _
  add_le x y := by rw [map_add]; exact hg.add_le ..
  smul a x := by rw [map_smul, hg.smul]
  nonarch hv x y := by simp only [map_add]; exact hg.nonarch hv _ _

theorem scale {c : ℝ} (hc : 0 ≤ c) : IsSeminorm v (fun x => c * g x) where
  nonneg x := mul_nonneg hc (hg.nonneg x)
  add_le x y := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hg.add_le ..) hc
  smul a x := by rw [hg.smul, mul_left_comm]
  nonarch hv x y := by
    beta_reduce
    rw [← mul_max_of_nonneg _ _ hc]
    exact mul_le_mul_of_nonneg_left (hg.nonarch hv _ _) hc

theorem sum_le (s : Finset ι) (f : ι → V) :
    g (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hg.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hg.add_le ..).trans (add_le_add le_rfl ih)

theorem sum_bound_nonarch (hv : ¬IsArch v) {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) : g (∑ i ∈ s, f i) ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [hg.map_zero] using hC
  exact ((hg.nonarch hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

theorem sum_bound {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) :
    g (∑ i ∈ s, f i) ≤ exp (arch v (log s.card)) * C := by
  by_cases hv : IsArch v
  · refine (hg.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [arch_eq hv, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) hC
  · simpa only [arch_eq_zero hv, exp_zero, one_mul] using hg.sum_bound_nonarch hv hC h

theorem sum_bound' [Fintype ι] {f : ι → V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, g (f i) ≤ C) :
    g (∑ i, f i) ≤ exp (arch v (log (Fintype.card ι))) * C :=
  hg.sum_bound hC (fun i _ => h i)

end IsSeminorm

theorem isSeminorm_iSup {g : ι → V → ℝ} (hg : ∀ i, IsSeminorm v (g i))
    (hb : ∀ x, BddAbove (Set.range (fun i => g i x))) :
    IsSeminorm v (fun x => ⨆ i, g i x) := by
  have h0 (x : V) : 0 ≤ ⨆ i, g i x := iSup_nonneg fun i => (hg i).nonneg x
  refine ⟨h0, fun x y => Real.iSup_le ?_ (add_nonneg (h0 _) (h0 _)),
    fun a x => ?_, fun hv x y => Real.iSup_le ?_ ((h0 _).trans (le_max_left ..))⟩
  · exact fun i => ((hg i).add_le x y).trans (add_le_add (le_ciSup (hb x) i) (le_ciSup (hb y) i))
  · rw [mul_iSup_of_nonneg ((abv v).nonneg _)]
    exact iSup_congr (fun i => (hg i).smul a x)
  · exact fun i => ((hg i).nonarch hv x y).trans (max_le_max (le_ciSup (hb x) i) (le_ciSup (hb y) i))

/-! ## Local gauges -/

namespace IsGauge

variable {g : V → ℝ} (hg : IsGauge v g)
include hg

theorem zero_iff (x : V) : g x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact hg.map_zero⟩
  by_contra hx
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨C, hc⟩ := hg.bound f
  specialize hc x
  norm_num [h, hf] at hc

theorem pos {x : V} (hx : x ≠ 0) : 0 < g x :=
  (hg.nonneg _).lt_of_ne' ((hg.zero_iff _).not.mpr hx)

theorem bound_exp (f : V →ₗ[K] K) : ∃ c : ℝ, ∀ x, abv v (f x) ≤ exp c * g x := by
  obtain ⟨C, h⟩ := hg.bound f
  exact ⟨log C, fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_exp_log _) (hg.nonneg _))⟩

theorem bound_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ c : ℝ, ∀ x i, abv v (f i x) ≤ exp c * g x := by
  choose c h using fun i => hg.bound_exp (f i)
  obtain ⟨d, hd⟩ := (Set.finite_range c).bddAbove
  exact ⟨d, fun x i => (h i x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| hd <| Set.mem_range_self i) (hg.nonneg _))⟩

theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    IsGauge v (fun x => g (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨hg.toIsSeminorm.comp _, fun l => ?_⟩
  obtain ⟨C, h⟩ := hg.bound (l.comp r)
  refine ⟨C, fun x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h (f x)

theorem submodule (S : Submodule K V) : IsGauge v (fun x : S => g x) :=
  hg.comp S.subtype_injective

theorem of_le {h : V → ℝ} (hh : IsSeminorm v h) (C : ℝ)
    (hC : ∀ x, g x ≤ C * h x) : IsGauge v h := by
  refine ⟨hh, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp f
  refine ⟨exp c * C, fun x => (hc x).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _) (exp_pos _).le

theorem scale {c : ℝ} (hc : 0 < c) : IsGauge v (fun x => c * g x) :=
  hg.of_le (hg.toIsSeminorm.scale hc.le) (c⁻¹) (fun _ => (inv_mul_cancel_left₀ hc.ne' _).symm.le)

end IsGauge

/-! ## Global gauges -/

namespace Good

variable {g : P → V → ℝ} (hg : Good g)
include hg

theorem isGauge (v) : IsGauge v (g v) := by
  refine ⟨hg.seminorm v, fun f => ?_⟩
  obtain ⟨E, -, h⟩ := hg.lower f
  exact ⟨_, h v⟩

theorem nonneg (v) (x) : 0 ≤ g v x := (hg.seminorm v).nonneg x

theorem pos (v) {x} (hx : x ≠ 0) : 0 < g v x := (hg.isGauge v).pos hx

theorem map_zero (v) : g v 0 = 0 := (hg.seminorm v).map_zero

theorem smul (v) (a : K) (x) : g v (a • x) = abv v a * g v x :=
  (hg.seminorm v).smul ..

theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    Good (fun v x => g v (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨fun v => (hg.seminorm v).comp _, fun _ => hg.upper _, fun l => ?_⟩
  obtain ⟨E, hE, h⟩ := hg.lower (l.comp r)
  refine ⟨E, hE, fun v x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h v (f x)

theorem submodule (S : Submodule K V) : Good (fun v (x : S) => g v x) :=
  hg.comp S.subtype_injective

variable [Laws P]

theorem upper_finite [Finite ι] (x : ι → V) :
    ∃ E, Light E ∧ ∀ v i, g v (x i) ≤ exp (E v) := by
  choose E hE h using fun i => hg.upper (x i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v i => (h i v).trans (exp_le_exp.mpr <| h' v i)⟩

theorem lower_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x i, abv v (f i x) ≤ exp (E v) * g v x := by
  choose E hE h using fun i => hg.lower (f i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v x i => (h i v x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| h' v i) (hg.nonneg ..))⟩

theorem of_compare {h : P → V → ℝ} (hs : ∀ v, IsSeminorm v (h v))
    {E F : P → ℝ} (hE : Light E) (hF : Light F)
    (he : ∀ v x, g v x ≤ exp (E v) * h v x)
    (hf : ∀ v x, h v x ≤ exp (F v) * g v x) : Good h := by
  refine ⟨hs, fun x => ?_, fun f => ?_⟩
  · obtain ⟨A, hA, ha⟩ := hg.upper x
    refine ⟨_, hF.add hA, fun v => (hf _ _).trans ?_⟩
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left (ha _) (exp_pos _).le
  · obtain ⟨A, hA, ha⟩ := hg.lower f
    refine ⟨_, hA.add hE, fun v x => (ha _ _).trans ?_⟩
    rw [exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (he _ _) (exp_pos _).le

theorem scale {E : P → ℝ} (hE : Light E) :
    Good (fun v x => exp (E v) * g v x) := by
  refine hg.of_compare (fun v => (hg.seminorm v).scale (exp_pos _).le) hE.neg hE
    (fun v x => ?_) (fun _ _ => le_rfl)
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

theorem light_log (x : V) : Light fun v => log (g v x) := by
  by_cases hx : x = 0
  · simpa only [hx, hg.map_zero, log_zero] using (light_zero (P := P))
  obtain ⟨A, hA, ha⟩ := hg.upper x
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨B, hB, hb⟩ := hg.lower f
  refine light_squeeze hB.neg hA (fun v => ?_) (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (ha v))
  rw [← exp_le_exp, exp_log (hg.pos v hx), exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _), mul_comm]
  simpa [hf] using hb v x

theorem hasMean_height (x : V) : HasMean (fun v => log (g v x)) (height g x) :=
  (hg.light_log _).hasMean

theorem height_zero : height g 0 = 0 := by simp [height, hg.map_zero, mean_zero]

theorem height_smul {a : K} (ha : a ≠ 0) (x : V) :
    height g (a • x) = height g x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  have e v : log (g v (a • x)) = log (abv v a) + log (g v x) := by
    rw [hg.smul, log_mul (by simpa) (hg.pos v hx).ne']
  unfold height
  simp_rw [e]
  exact (((hasMean_log _).add (hg.hasMean_height _)).eq).trans (zero_add _)

theorem height_le {x : V} (hx : x ≠ 0)
    {E : P → ℝ} (hE : Light E) (h : ∀ v, g v x ≤ exp (E v)) :
    height g x ≤ mean E :=
  (hg.hasMean_height x).le hE.hasMean (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (h v))

theorem neg_le_height {x : V} {a : K} (ha : a ≠ 0)
    {E : P → ℝ} (hE : Light E) (h : ∀ v, abv v a ≤ exp (E v) * g v x) :
    - mean E ≤ height g x := by
  rw [neg_le_iff_add_nonneg']
  refine (hasMean_log a).le (hE.hasMean.add (hg.hasMean_height _)) (fun v => ?_)
  exact (log_le_iff_le_exp ((abv v).pos ha)).mpr ((h v).trans (by
    rw [exp_add]; exact mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le))

end Good

/-! ## Sup and test gauges -/

theorem isGauge_abv (v : P) : IsGauge v (abv v) where
  toIsSeminorm := isSeminorm_abv v
  bound f := by
    refine ⟨abv v (f 1), fun x => ?_⟩
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

theorem good_abv [Laws P] : Good (fun v : P => abv v) where
  seminorm := isSeminorm_abv
  upper x := ⟨_, light_log x, fun _ => le_exp_log _⟩
  lower f := by
    refine ⟨_, light_log (f 1), fun v x => ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_exp_log _) ((abv v).nonneg _))
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

omit [AddCommGroup V] [Module K V] in
theorem copies_le {g : V → ℝ} {x : ι → V} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, g (x i) ≤ c) : copies g x ≤ c := Real.iSup_le h hc

omit [AddCommGroup V] [Module K V] in
theorem le_copies [Finite ι] (g : V → ℝ) (x : ι → V) (i : ι) :
    g (x i) ≤ copies g x := le_ciSup (Set.finite_range (fun i => g (x i))).bddAbove i

theorem IsSeminorm.copies [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g) :
    IsSeminorm v (copies (ι := ι) g) :=
  isSeminorm_iSup (fun i => hg.comp (LinearMap.proj (φ := fun _ => V) i))
    (fun _ => (Set.finite_range _).bddAbove)

theorem IsSeminorm.copies_single [Finite ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) (i : ι) (x : V) : Gauge.copies g (Pi.single i x) = g x := by
  apply le_antisymm
  · refine copies_le (hg.nonneg _) fun j => ?_
    by_cases h : j = i
    · rw [h, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, hg.map_zero]; exact hg.nonneg _
  · simpa using le_copies g (Pi.single i x) i

theorem IsSeminorm.bound_on_copies [Fintype ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) {h : W → ℝ} (hh : IsSeminorm v h)
    (f : (ι → V) →ₗ[K] W) {c : ℝ}
    (hf : ∀ y i, h (f (Pi.single i y)) ≤ exp c * g y) (x) :
    h (f x) ≤ exp (arch v (log (Fintype.card ι)) + c) * Gauge.copies g x := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  rw [exp_add, mul_assoc]
  exact hh.sum_bound' (mul_nonneg (exp_pos _).le (hg.copies.nonneg _))
    (fun i => (hf _ i).trans <| mul_le_mul_of_nonneg_left (le_copies g x i) (exp_pos _).le)

theorem IsGauge.copies [Finite ι] {g : V → ℝ} (hg : IsGauge v g) :
    IsGauge v (copies (ι := ι) g) := by
  refine ⟨hg.toIsSeminorm.copies, fun f => ?_⟩
  cases nonempty_fintype ι
  obtain ⟨c, hc⟩ := hg.bound_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
  exact ⟨_, hg.bound_on_copies (isSeminorm_abv _) f (c := c) hc⟩

theorem Good.copies [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) :
    Good (fun v => copies (ι := ι) (g v)) := by
  refine ⟨fun v => (hg.seminorm v).copies, fun x => ?_, fun f => ?_⟩
  · obtain ⟨E, hE, h⟩ := hg.upper_finite x
    exact ⟨E, hE, fun v => copies_le (exp_pos _).le (h v)⟩
  · cases nonempty_fintype ι
    obtain ⟨E, hE, h⟩ := hg.lower_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
    exact ⟨_, (light_arch _).add hE,
      fun v => (hg.seminorm v).bound_on_copies (isSeminorm_abv _) f (c := E v) (h v)⟩

theorem sup_nonneg (v : P) (x : ι → K) : 0 ≤ sup v x :=
  iSup_nonneg (fun _ => (abv v).nonneg _)

theorem sup_le {x : ι → K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, abv v (x i) ≤ c) :
    sup v x ≤ c := Real.iSup_le h hc

theorem le_sup [Finite ι] (v : P) (x : ι → K) (i : ι) :
    abv v (x i) ≤ sup v x := le_copies _ _ _

theorem isGauge_sup [Finite ι] (v : P) : IsGauge v (sup (ι := ι) v) :=
  (isGauge_abv v).copies

theorem good_sup [Laws P] [Finite ι] : Good (sup (P := P) (ι := ι)) :=
  good_abv.copies

@[simp]
theorem sup_single [Finite ι] [DecidableEq ι] (v : P) (i : ι) (x : K) :
    sup v (Pi.single i x) = abv v x :=
  (isSeminorm_abv v).copies_single i x

theorem le_test [Finite ι] (v : P) (f : V →ₗ[K] (ι → K)) (x : V) (i : ι) :
    abv v (f x i) ≤ test v f x := le_sup v (f x) i

theorem test_le {f : V →ₗ[K] (ι → K)} {x : V} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, abv v (f x i) ≤ c) : test v f x ≤ c :=
  sup_le hc h

theorem test_nonneg (v : P) (f : V →ₗ[K] (ι → K)) (x : V) : 0 ≤ test v f x :=
  sup_nonneg v (f x)

theorem isSeminorm_test [Finite ι] (v : P) (f : V →ₗ[K] (ι → K)) :
    IsSeminorm v (test v f) :=
  (isGauge_sup v).toIsSeminorm.comp f

theorem isGauge_test [Finite ι] (v : P) {f : V →ₗ[K] (ι → K)}
    (hf : Function.Injective f) : IsGauge v (test v f) :=
  (isGauge_sup v).comp hf

theorem good_test [Laws P] [Finite ι] {f : V →ₗ[K] (ι → K)}
    (hf : Function.Injective f) : Good (fun v : P => test v f) :=
  good_sup.comp hf

theorem height_sup_nonneg [Laws P] [Finite ι] (x : ι → K) :
    0 ≤ height (sup (P := P)) x := by
  by_cases hx : x = 0
  · rw [hx, good_sup.height_zero]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
  have := (good_sup (P := P)).neg_le_height (x := x) hi light_zero
    (fun v => by simpa using le_sup v x i)
  simpa [mean_zero] using this

theorem height_test_nonneg [Laws P] [Finite ι] (f : V →ₗ[K] (ι → K)) (x : V) :
    0 ≤ height (fun v : P => test v f) x :=
  height_sup_nonneg (f x)

/-! ## Estimates via a basis -/

theorem isGauge_repr [Finite ι] (v : P) (b : Basis ι K V) :
    IsGauge v (fun x => sup v (b.repr x)) := by
  simpa only [LinearEquiv.coe_coe, Basis.equivFun_apply] using
    (isGauge_sup v).comp (f := b.equivFun.toLinearMap) b.equivFun.injective

theorem good_repr [Laws P] [Finite ι] (b : Basis ι K V) :
    Good (fun v : P => fun x => sup v (b.repr x)) := by
  simpa only [LinearEquiv.coe_coe, Basis.equivFun_apply] using
    (good_sup (P := P)).comp (f := b.equivFun.toLinearMap) b.equivFun.injective

@[simp]
theorem sup_repr_self [Finite ι] (v : P) (b : Basis ι K V) (i) :
    sup v (b.repr (b i)) = 1 := by simp [Finsupp.single_eq_pi_single]

theorem IsSeminorm.le_of_basis [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {x : V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, abv v (b.repr x i) * g (b i) ≤ C) :
    g x ≤ exp (arch v (log (finrank K V))) * C := by
  cases nonempty_fintype ι
  rw [← b.sum_repr x, Module.finrank_eq_card_basis b]
  exact hg.sum_bound' hC (fun i => by rw [hg.smul]; exact h i)

theorem IsSeminorm.le_repr [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {c : ℝ} (h : ∀ i, g (b i) ≤ exp c) (x : V) :
    g x ≤ exp (arch v (log (finrank K V)) + c) * sup v (b.repr x) := by
  rw [exp_add, mul_assoc, mul_comm (exp c)]
  exact hg.le_of_basis b (mul_nonneg (sup_nonneg ..) (exp_pos _).le)
    (fun i => mul_le_mul (le_sup v _ i) (h i) (hg.nonneg _) (sup_nonneg ..))

theorem isGauge_of_basis [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) (c : ℝ) (h : ∀ x i, abv v (b.repr x i) ≤ exp c * g x) : IsGauge v g :=
  (isGauge_repr v b).of_le hg (exp c) fun x =>
    sup_le (mul_nonneg (exp_pos _).le (hg.nonneg _)) (h x)

theorem good_of_basis [Laws P] [Finite ι] {g : P → V → ℝ}
    (hg : ∀ v, IsSeminorm v (g v)) (b : Basis ι K V)
    {E F : P → ℝ} (hE : Light E) (hF : Light F)
    (he : ∀ v i, g v (b i) ≤ exp (E v))
    (hf : ∀ v x i, abv v (b.repr x i) ≤ exp (F v) * g v x) : Good g :=
  (good_repr b).of_compare hg hF ((light_arch _).add hE)
    (fun v x => sup_le (mul_nonneg (exp_pos _).le ((hg v).nonneg _)) (hf v x))
    (fun v x => (hg v).le_repr b (he v) x)

theorem exists_exp_upper [Finite ι] (x : ι → ℝ) :
    ∃ c : ℝ, ∀ i, x i ≤ exp c := by
  obtain ⟨C, hC⟩ := (Set.finite_range x).bddAbove
  exact ⟨_, fun i => (hC (Set.mem_range_self i)).trans (le_exp_log _)⟩

theorem IsGauge.lower_basis [Finite ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    ∃ c : ℝ, ∀ x i, abv v (b.repr x i) ≤ exp c * g x :=
  hg.bound_finite b.coord

theorem Good.lower_basis [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) (b : Basis ι K V) :
    ∃ E, Light E ∧ ∀ v x i, abv v (b.repr x i) ≤ exp (E v) * g v x :=
  hg.lower_finite b.coord

theorem IsSeminorm.compare_basis [Finite ι]
    {g h : V → ℝ} (hg : IsSeminorm v g) (hh : IsSeminorm v h)
    (b : Basis ι K V) {c d : ℝ} (hc : ∀ i, g (b i) ≤ exp c)
    (hd : ∀ x i, abv v (b.repr x i) ≤ exp d * h x) (x) :
    g x ≤ exp (arch v (log (finrank K V)) + c + d) * h x := by
  refine (hg.le_repr b hc x).trans ?_
  rw [exp_add _ d, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sup_le (mul_nonneg (exp_pos _).le (hh.nonneg _)) (hd x)) (exp_pos _).le

theorem IsGauge.bound_map [FiniteDimensional K V]
    {g : V → ℝ} {h : W → ℝ} (hg : IsGauge v g) (hh : IsSeminorm v h) (f : V →ₗ[K] W) :
    ∃ c : ℝ, ∀ x, h (f x) ≤ exp c * g x := by
  let b := Module.finBasis K V
  obtain ⟨c, hc⟩ := exists_exp_upper (fun i => h (f (b i)))
  obtain ⟨d, hd⟩ := hg.lower_basis b
  exact ⟨_, (hh.comp f).compare_basis hg.toIsSeminorm b hc hd⟩

theorem Good.bound_map [Laws P] [FiniteDimensional K V]
    {g : P → V → ℝ} {h : P → W → ℝ} (hg : Good g) (hh : Good h) (f : V →ₗ[K] W) :
    ∃ E, Light E ∧ ∀ v x, h v (f x) ≤ exp (E v) * g v x := by
  let b := Module.finBasis K V
  obtain ⟨E, hE, he⟩ := hh.upper_finite (fun i => f (b i))
  obtain ⟨F, hF, hf⟩ := hg.lower_basis b
  exact ⟨_, ((light_arch _).add hE).add hF,
    fun v => ((hh.seminorm v).comp f).compare_basis (hg.seminorm v) b (he v) (hf v)⟩

end OAI.NumberTheory.Transcendence.Arith.Gauge
