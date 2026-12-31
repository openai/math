module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Sweep

/-!
# Crystalline period rank: conclusions

`Quantitative` records the quantitative rank and complement results.
See `Final` for its proof. We also derive the qualitative consequences:
`tendsto_loss`, `exceptional` and `simultaneous`.

Reference: P7 two:p:rank and concluding paragraphs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Coda

open Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

/-- Bounds without the rate, at a single measurement, simultaneously for all setups. -/
def Signs (X : Ruler (Seam p)) : Prop :=
  ∀ {T : Type} [CommRing T] {e : Type} [Fintype e] [DecidableEq e] {r b R : ℕ}
    {g : Seam p →+* T} {f : T →+* Matrix e e (Seam p)}
    {P : Matrix (Fin r) (Fin b) T}, Setup p g f P R →
    0 ≤ loss (X.coeffs f) P R ∧
    (R = b → ∀ l : ℤ_[p], shortfall (X.coeffs f) P (Zmap p g l) ∈ Set.Icc 0 (2 * b : ℝ))

/-- The quantitative conclusions: signs and estimates. -/
structure Quantitative (A : Survey p) : Prop where
  signs (H : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ J t η, (Sweep.mk J m t).adapted H η →
      ∀ X ∈ A ⟨J, m, t⟩ η, Signs X
  estimate {T : Type} [CommRing T] {e : Type} [Fintype e] [DecidableEq e] {r b R : ℕ}
    {g : Seam p →+* T} {f : T →+* Matrix e e (Seam p)}
    {P : Matrix (Fin r) (Fin b) T} (h : Setup p g f P R) : Estimate A g f P R

variable {A : Survey p}
variable {T : Type} [CommRing T]
  {e : Type} [Fintype e] [DecidableEq e] {r b R : ℕ}
  {g : Seam p →+* T} {f : T →+* Matrix e e (Seam p)}
  {P : Matrix (Fin r) (Fin b) T}

private lemma divisor (g : Seam p →+* T) : (p : T) ∣ g (key p) := by
  rw [key, map_mul, map_natCast]; exact dvd_mul_right _ _

section
variable [RankAPI]

private lemma transfer (h : Setup p g f P R)
    {k : ℕ} {X : Ruler (Seam p)} {δ : ℝ} (valid : X.Valid ((key p)^k) δ) :
    (X.coeffs f).Valid ((g (key p))^k) δ := by
  rw [← map_pow]
  have := h.basis
  exact RankAPI.coeffs _ _ _ (h.scalar _) _ _ valid

private lemma sign {X : Ruler (Seam p)} {s} {δ} (valid : X.Valid s δ) : Signs X := by
  intro T _ e _ _ r b R g f P h
  have next (k : ℕ) : ∃ d, (X.coeffs f).Valid ((g (key p))^k) d := by
    obtain ⟨test, _, law⟩ := valid
    exact ⟨_, transfer h ⟨test, le_of_eq (sub_sub_cancel _ _), law⟩⟩
  constructor
  · obtain ⟨k, bound⟩ := RankAPI.main _ _ _ h.cert
    obtain ⟨_, hk⟩ := next k
    exact (bound _ _ hk).1
  · rintro rfl l
    obtain ⟨k, bound⟩ := RankAPI.average (Zmap p g) _ _ h.size (divisor g) h.cert
      (fun _ : Fin 1 => l) (Function.injective_of_subsingleton _)
    obtain ⟨_, hk⟩ := next k
    exact (bound _ _ hk).1 0

theorem proveQuantitative (acc : Accuracy p A) : Quantitative A where
  signs H := by
    obtain ⟨_, _, h⟩ := acc 0
    exact (h H).mono fun _ valid J t η ha X hx => sign (valid J t η ha X hx)
  estimate {T _ e _ _ r b R g f P} h := by
    constructor
    · obtain ⟨k, bound⟩ := RankAPI.main _ _ _ h.cert
      obtain ⟨C, pos, hc⟩ := acc k
      exact ⟨C, pos, fun H => (hc H).mono fun _ valid J t η ha X hx =>
        bound _ _ (transfer h (valid J t η ha X hx))⟩
    · rintro rfl n u hu
      obtain ⟨k, bound⟩ := RankAPI.average (Zmap p g) _ _ h.size (divisor g) h.cert u hu
      obtain ⟨C, pos, hc⟩ := acc k
      refine ⟨C, pos, fun H => (hc H).mono fun _ valid J t η ha X hx => ?_⟩
      obtain ⟨signs, mean⟩ := bound _ _ (transfer h (valid J t η ha X hx))
      exact ⟨fun i => (signs i).1, mean⟩

end

section
open Matrix

/-- On ordinary ℤp entries, coefficient expansion takes a matrix to its ordinary
block expansion, tensoring with identity on the right. -/
theorem ordinary (h : Setup p g f P R) {m n : Type} (F : Matrix m n ℤ_[p]) :
    expand f (F.map (Zmap p g)) =
      (expand (algebraMap ℤ_[p] (Matrix e e ℤ_[p])) F).map (algebraMap _ _) := by
  ext i j
  simp only [expand, of_apply, map_apply, Zmap, RingHom.comp_apply, h.scalar]
  by_cases hij : i.2 = j.2 <;> simp [hij, Matrix.algebraMap_matrix_apply]

theorem Zmap_wr (g : Seam p →+* T) (l : ℤ_[p]) :
    (wr b r l).map (Zmap p g) = wr b r (Zmap p g l) := by
  ext
  simp [wr]

end

variable {ι : Type*}

/-- Measurements along a filter with m and J tending to infinity. -/
def Run (A : Survey p) (L : Filter ι) (X : ι → Ruler (Seam p)) : Prop :=
  ∃ (H : ℝ) (w : ι → Sweep) (η : ι → ℝ),
    Tendsto (fun i => (w i).m) L atTop ∧ Tendsto (fun i => (w i).J) L atTop ∧
    ∀ᶠ i in L, (w i).adapted H (η i) ∧ X i ∈ A (w i) (η i)

variable {X : ι → Ruler (Seam p)}

private lemma along {L : Filter ι} (run : Run A L X)
    {G} (h : Uniform A G) :
    ∃ δ : ι → ℝ, Tendsto δ L (𝓝 0) ∧ ∀ᶠ i in L, G (X i) (δ i) := by
  obtain ⟨H, w, η, hm, hj, hw⟩ := run
  obtain ⟨C, _, hc⟩ := h
  refine ⟨fun i => C * rate (w i).J (w i).m, ?_, ?_⟩
  · have a := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hj)
    have b := (tendsto_rpow_neg_atTop (y := 3/5) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.comp hm)
    simpa [rate, Function.comp_def, neg_div] using (a.add b).const_mul C
  · filter_upwards [hm.eventually (hc H), hw] with i hi wi
    exact hi _ _ _ wi.1 _ wi.2

/-- In any such run, the loss tends to zero. -/
theorem tendsto_loss (h : Estimate A g f P R)
    {L : Filter ι} (run : Run A L X) :
    Tendsto (fun i => loss ((X i).coeffs f) P R) L (𝓝 0) := by
  obtain ⟨δ, hδ, bound⟩ := along run h.rank
  obtain ⟨sign, upper⟩ := eventually_and.mp bound
  refine squeeze_zero' sign upper ?_
  simpa using hδ.const_mul (2 * R : ℝ)

/-- Finite lists have a uniform bound D for the absolute sum, up to
an error vanishing along the ultrafilter. Then outside countably
many parameters, values tend to zero along the ultrafilter. -/
private lemma countable_exception {Λ : Type*} (U : Ultrafilter ι)
    (s : Λ → ι → ℝ) (D : ℝ)
    (bound : ∀ {n : ℕ} (u : Fin n → Λ), Function.Injective u →
      ∃ g : ι → ℝ, Tendsto g U (𝓝 D) ∧
        ∀ᶠ i in (U : Filter ι), ∑ j, |s (u j) i| ≤ g i) :
    {l : Λ | ¬ Tendsto (s l) U (𝓝 0)}.Countable := by
  let bad (ε : ℝ) : Set Λ := {l | ∀ᶠ i in (U : Filter ι), ε ≤ |s l i|}
  have finite (ε : ℝ) (he : 0 < ε) : (bad ε).Finite := by
    by_contra hinf
    obtain ⟨n, hn⟩ := exists_nat_gt (D / ε)
    let z := Set.Infinite.natEmbedding _ hinf
    let u (j : Fin n) : Λ := z j
    obtain ⟨g, tg, hi⟩ := bound u <| Subtype.val_injective.comp (z.injective.comp Fin.val_injective)
    have all : ∀ᶠ i in (U : Filter ι), ∀ j : Fin n, ε ≤ |s (u j) i| :=
      eventually_all.mpr fun j => (z j).property
    apply (div_lt_iff₀ he |>.mp hn).not_ge
    apply ge_of_tendsto tg
    filter_upwards [all, hi] with i h j
    apply le_trans _ j
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  have : (⋃ n : ℕ, bad (1 / (n + 1))).Countable :=
    Set.countable_iUnion fun n => (finite _ (by positivity)).countable
  refine this.mono fun l hn => ?_
  change ¬ Tendsto (s l) _ _ at hn
  rw [Metric.tendsto_nhds] at hn
  push Not at hn
  obtain ⟨ε, he, h⟩ := hn
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  refine Set.mem_iUnion.mpr ⟨n, h.mono fun i hi => hn.le.trans ?_⟩
  simpa [Real.dist_eq] using hi

/-- In an ultrafilter run, the set of parameters failing convergence
of the shortfall to zero is countable. -/
theorem exceptional (h : Estimate A g f P b)
    {U : Ultrafilter ι} (run : Run A U X) :
    {l : ℤ_[p] | ¬ Tendsto (fun i =>
      shortfall ((X i).coeffs f) P (Zmap p g l)) U (𝓝 0)}.Countable := by
  let D := 2 * (b : ℝ) * (b * ((r : ℝ) - b))
  refine countable_exception U _ D ?_
  intro n u hu
  obtain ⟨δ, hδ, bound⟩ := along run (h.average rfl u hu)
  refine ⟨fun i => D + 2 * b * n * δ i, ?_, ?_⟩
  · simpa using (hδ.const_mul (2 * b * n : ℝ)).const_add D
  · filter_upwards [bound] with i hi
    apply le_trans _ hi.2
    exact Finset.sum_le_sum fun j _ => (abs_of_nonneg (hi.1 j)).le

/-- Avoid the union of countably many countable exceptional sets, for making
a simultaneous choice. -/
theorem simultaneous {I : Type*} [Countable I] {s : I → Set ℤ_[p]}
    (h : ∀ i, (s i).Countable) : ∃ l, ∀ i, l ∉ s i := by
  have d (x : ℤ_[p]) : Dense ({x}ᶜ : Set ℤ_[p]) := by
    intro y
    by_cases hy : y = x
    · subst y
      have hp := (Fact.out : p.Prime)
      have n : ‖(p : ℤ_[p])‖ < 1 := by
        rw [PadicInt.norm_p]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
      have t : Tendsto (fun n : ℕ => x + (p : ℤ_[p]) ^ n) atTop (𝓝 x) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one n).const_add x
      apply mem_closure_of_tendsto t
      exact Eventually.of_forall fun i => add_ne_left.mpr (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
    · exact subset_closure hy
  let bad := ⋃ i, s i
  have : Countable bad := Set.countable_iUnion h
  obtain ⟨l, hl⟩ := (dense_iInter_of_isOpen
    (fun _ => isClosed_singleton.isOpen_compl) (fun x : bad => d x)).nonempty
  exact ⟨l, fun i hi => Set.mem_iInter.mp hl ⟨l, Set.mem_iUnion.mpr ⟨i, hi⟩⟩ rfl⟩

open Real

/-- Example temperatures at the end of two:p:rank.
Plug in c = 2 and c = -2. Here e is the number of coefficient coordinates,
and exp(-w.t) is B. -/
def temperature (p e : ℕ) (c : ℝ) (w : Sweep) : ℝ :=
  exp (- ((w.m : ℝ) ^ (2/5 : ℝ)) + c * (w.m : ℝ) ^ (1/5 : ℝ)) /
    (exp (-w.t) * √(e * w.m * w.d * log p))

theorem temperature_adapted {e : ℕ} (he : 0 < e) (c : ℝ) :
    ∃ H : ℝ, ∀ w : Sweep, 100 < w.J → 0 < w.m → w.J ∣ 100 * w.m →
      w.adapted H (temperature p e c w) := by
  let a := e * (100 : ℝ) * log p
  have lp : 0 < log p := log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have pa : 0 < a := by unfold a; positivity
  refine ⟨|c| + |log a| / 2 + 5, fun w hJ hm hd => ?_⟩
  unfold temperature
  rw [show (e : ℝ) * w.m * w.d * log p = a * ((w.m : ℝ) * w.m) by
    unfold Sweep.d a
    push_cast
    ring]
  have m1 : 1 ≤ (w.m : ℝ) := by exact_mod_cast hm
  refine ⟨hJ, hm, hd, by positivity, ?_⟩
  rw [log_div, log_exp, log_mul, log_exp, log_sqrt, log_mul, log_mul (x := (w.m : ℝ))] <;>
    try positivity
  let r := (w.m : ℝ) ^ (1/5 : ℝ)
  have hr : 1 ≤ r := one_le_rpow m1 (by norm_num)
  have lg : |log w.m| ≤ 5 * r := by
    rw [abs_of_nonneg (log_nonneg m1)]
    convert log_le_rpow_div (by positivity : 0 ≤ (w.m : ℝ)) (show (0 : ℝ) < 1/5 by norm_num) using 1
    unfold r
    ring
  calc
    _ = |c * r - log a / 2 - log w.m| := by congr 1; unfold r; ring
    _ ≤ |c * r| + |log a / 2| + |log w.m| :=
      (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
    _ ≤ |c| * r + |log a| / 2 * r + 5 * r := by
      rw [abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ r),
        abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      gcongr
      exact le_mul_of_one_le_right (by positivity) hr
    _ = _ := by rw [← add_mul, ← add_mul]

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Coda
