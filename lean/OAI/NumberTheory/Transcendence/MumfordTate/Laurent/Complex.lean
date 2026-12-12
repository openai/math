module

public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Evaluating complex Laurent series

We bridge the two faces of meromorphic germs:
* summation at a point (`HasSumAt`), on a punctured disk (`Represents`) or as
  a germ (`AtZero`), compatible with algebraic operations on `LaurentSeries`;
* the analytic API of `MeromorphicAt`.

A function on the punctured disk admits a representing series iff it is holomorphic
and extends meromorphically over the puncture. The series is then unique, the order
matches, and differentiation may be done termwise.
-/

@[expose] public section
noncomputable section

open HahnSeries Set Filter Topology Metric OAI.NumberTheory.Transcendence

namespace LaurentSeries

/-- Summation at a point. Meaningful for nonzero `z`; at zero returns
the constant coefficient even if there is a pole. -/
def HasSumAt (s : ℂ⸨X⸩) (z w : ℂ) : Prop :=
  HasSum (fun n : ℤ => s.coeff n * z ^ n) w

variable {s t : ℂ⸨X⸩} {z x y : ℂ}

lemma HasSumAt.unique (hs : s.HasSumAt z x) (ht : s.HasSumAt z y) : x = y :=
  HasSum.unique hs ht

lemma HasSumAt.zero : HasSumAt 0 z 0 := by simp [HasSumAt]

lemma HasSumAt.add (hs : s.HasSumAt z x) (ht : t.HasSumAt z y) :
    HasSumAt (s + t) z (x + y) := by
  simpa only [HasSumAt, coeff_add, add_mul] using HasSum.add hs ht

lemma HasSumAt.neg (hs : s.HasSumAt z x) : HasSumAt (-s) z (-x) := by
  simpa only [HasSumAt, coeff_neg, neg_mul] using HasSum.neg hs

lemma HasSumAt.sub (hs : s.HasSumAt z x) (ht : t.HasSumAt z y) :
    HasSumAt (s - t) z (x - y) := by simpa [sub_eq_add_neg] using hs.add ht.neg

lemma HasSumAt.smul (c : ℂ) (hs : s.HasSumAt z x) : HasSumAt (c • s) z (c * x) := by
  simpa only [HasSumAt, coeff_smul, smul_eq_mul, mul_assoc] using HasSum.mul_left c hs

lemma HasSumAt.single (i : ℤ) (c : ℂ) :
    HasSumAt (single i c) z (c * z ^ i) := by
  simpa [HasSumAt, coeff_single] using hasSum_single i
    (f := fun n => (HahnSeries.single i c).coeff n * z ^ n)
    (fun n hn => by simp [hn])

lemma HasSumAt.C (c : ℂ) : HasSumAt (C c) z c := by
  simpa [C_apply] using HasSumAt.single (z := z) 0 c

lemma HasSumAt.one : HasSumAt 1 z 1 := by simpa using HasSumAt.C (z := z) 1

lemma HasSumAt.mul (hs : s.HasSumAt z x) (ht : t.HasSumAt z y) (hz : z ≠ 0) :
    HasSumAt (s*t) z (x*y) := by
  unfold HasSumAt at *
  have h := hs.mul ht (by
    apply Summable.of_norm
    simpa only [norm_mul] using hs.summable.norm.mul_of_nonneg ht.summable.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  let F (i : ℤ) := Finset.antidiagonal s.isPWO_support t.isPWO_support i
  let g : ((i : ℤ) × F i) → ℤ × ℤ := fun p => p.2
  have inj : Function.Injective g := by
    rintro ⟨i, ij, hi⟩ ⟨j, jk, hj⟩ (rfl : ij = jk)
    obtain rfl := (Finset.mem_antidiagonal.mp hi).2.2
    obtain rfl := (Finset.mem_antidiagonal.mp hj).2.2
    rfl
  refine ((inj.hasSum_iff ?_).mpr h).sigma fun i => ?_
  · intro p hp
    by_cases hs : s.coeff p.1 = 0
    · simp [hs]
    by_cases ht : t.coeff p.2 = 0
    · simp [ht]
    exact (hp ⟨⟨_, p, Finset.mem_antidiagonal.mpr ⟨hs, ht, rfl⟩⟩, rfl⟩).elim
  · rw [coeff_mul, Finset.sum_mul, ← Finset.sum_attach (F i)]
    refine (hasSum_fintype _).congr_fun fun j => ?_
    dsimp [g]
    rw [mul_mul_mul_comm, ← zpow_add₀ hz, (Finset.mem_antidiagonal.mp j.2).2.2]

lemma HasSumAt.pow (hs : s.HasSumAt z x) (hz : z ≠ 0) (n : ℕ) :
    HasSumAt (s ^ n) z (x ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact .one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hs hz

lemma HasSumAt.sum {ι : Type*} (S : Finset ι) {s : ι → ℂ⸨X⸩} {x : ι → ℂ}
    (h : ∀ i ∈ S, HasSumAt (s i) z (x i)) :
    HasSumAt (∑ i ∈ S, s i) z (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add <|
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)

open scoped PowerSeries

lemma hasSumAt_coe (p : ℂ⟦X⟧) :
    HasSumAt p z x ↔ HasSum (fun n => PowerSeries.coeff n p * z ^ n) x := by
  unfold HasSumAt
  rw [← (Nat.cast_injective (R := ℤ)).hasSum_iff]
  · simp [Function.comp_def, coeff_coe_powerSeries]
  · intro i hi
    have : i < 0 := lt_of_not_ge fun h => hi ⟨i.toNat, Int.toNat_of_nonneg h⟩
    rw [(hasOrder_coe p).coeff_eq_zero this, zero_mul]

lemma hasSumAt_mapHom {R : Type*} [CommRing R] (φ : R →+* ℂ) (s : R⸨X⸩) :
    HasSumAt (mapHom φ s) z x ↔ HasSum (fun n => φ (s.coeff n) * z ^ n) x := by
  simp only [HasSumAt, coeff_mapHom]

open scoped Polynomial in
lemma HasSumAt.polynomial (p : ℂ[X]) (z : ℂ) :
    HasSumAt (p : ℂ⟦X⟧) z (p.eval z) := by
  rw [hasSumAt_coe]
  have := hasSum_taylorSeries
    (f := fun z => p.eval z)
    (fun w _ => (AnalyticOnNhd.eval_polynomial p w trivial).differentiableAt.differentiableWithinAt)
    (x := 0) (r := ‖z‖+1) (z := z) (by simp)
  simpa only [sub_zero, taylorSeries_zero_polynomial] using this

lemma hasSumAt_expand (e : ℕ+) :
    HasSumAt (expand e s) z x ↔ HasSumAt s (z ^ (e : ℕ)) x := by
  have hi : Function.Injective ((e : ℤ) * ·) :=
    mul_right_injective₀ (by positivity)
  unfold HasSumAt
  rw [← hi.hasSum_iff]
  · simp only [Function.comp_def, coeff_expand_mul, zpow_mul, zpow_natCast]
  · intro i h
    rw [coeff_expand_of_not_dvd, zero_mul]
    exact fun ⟨j, hj⟩ => h ⟨j, hj.symm⟩

lemma hasSumAt_rescale (u : ℂˣ) :
    HasSumAt (rescale u s) z x ↔ HasSumAt s (u * z) x := by
  simp [HasSumAt, coeff_rescale, mul_zpow, mul_assoc, mul_left_comm]

/-- The Laurent expansion on a punctured disk. -/
def Represents (s : ℂ⸨X⸩) (r : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ ⦃z : ℂ⦄, z ≠ 0 → ‖z‖ < r → HasSumAt s z (f z)

/-- The Laurent expansion as a meromorphic germ at 0. -/
def AtZero (s : ℂ⸨X⸩) (f : ℂ → ℂ) : Prop :=
  ∀ᶠ z in 𝓝[≠] (0:ℂ), HasSumAt s z (f z)

/-- Open punctured disk. -/
def punctured (r : ℝ) : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ < r}

variable {r r' : ℝ} {f g : ℂ → ℂ}

lemma punctured_eq (r) : punctured r = ball 0 r \ {0} := by
  ext z; simp [punctured, and_comm]

lemma isOpen_punctured : IsOpen (punctured r) := by
  rw [punctured_eq]
  exact isOpen_ball.sdiff isClosed_singleton

lemma punctured_mem (hr : 0 < r) : punctured r ∈ 𝓝[≠] (0:ℂ) := by
  rw [punctured_eq]
  exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin

lemma Represents.atZero (hs : Represents s r f) (hr : 0 < r) : AtZero s f :=
  mem_of_superset (punctured_mem hr) fun _ h => hs h.1 h.2

lemma AtZero.exists_represents (hs : AtZero s f) : ∃ r > 0, Represents s r f := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.mp hs
  exact ⟨r, hr, fun z hz hzr => h ⟨by simpa using hzr, hz⟩⟩

lemma Represents.congr (hs : Represents s r f) (eq : EqOn f g (punctured r)) :
    Represents s r g :=
  fun _ hz h => eq ⟨hz, h⟩ ▸ hs hz h

lemma Represents.mono (hs : Represents s r f) (hr : r' ≤ r) : Represents s r' f :=
  fun _ hz h => hs hz (h.trans_le hr)

lemma AtZero.congr (hs : AtZero s f) (eq : f =ᶠ[𝓝[≠] 0] g) : AtZero s g :=
  (eq.and hs).mono fun _ ⟨e, h⟩ => e ▸ h

lemma Represents.zero : Represents 0 r 0 :=
  fun _ _ _ => .zero

lemma Represents.one : Represents 1 r 1 :=
  fun _ _ _ => .one

lemma Represents.single (i : ℤ) (c : ℂ) :
    Represents (single i c) r (fun z => c * z ^ i) :=
  fun _ _ _ => .single i c

lemma Represents.C (c : ℂ) :
    Represents (C c) r (fun _ => c) :=
  fun _ _ _ => .C c

lemma Represents.neg (hs : Represents s r f) :
    Represents (-s) r (-f) :=
  fun _ hz h => (hs hz h).neg

lemma Represents.add (hs : Represents s r f) (ht : Represents t r g) :
    Represents (s + t) r (f + g) :=
  fun _ hz h => (hs hz h).add (ht hz h)

lemma Represents.sub (hs : Represents s r f) (ht : Represents t r g) :
    Represents (s - t) r (f - g) :=
  fun _ hz h => (hs hz h).sub (ht hz h)

lemma Represents.mul (hs : Represents s r f) (ht : Represents t r g) :
    Represents (s * t) r (f * g) :=
  fun _ hz h => (hs hz h).mul (ht hz h) hz

lemma AtZero.zero : AtZero 0 0 :=
  Eventually.of_forall fun _ => .zero

lemma AtZero.one : AtZero 1 1 :=
  Eventually.of_forall fun _ => .one

lemma AtZero.single (i : ℤ) (c : ℂ) :
    AtZero (single i c) (fun z => c * z ^ i) :=
  Eventually.of_forall fun _ => .single i c

lemma AtZero.C (c : ℂ) :
    AtZero (C c) (fun _ => c) :=
  Eventually.of_forall fun _ => .C c

lemma AtZero.neg (hs : AtZero s f) :
    AtZero (-s) (-f) := by
  unfold AtZero at *
  filter_upwards [hs] with z hs using hs.neg

lemma AtZero.add (hs : AtZero s f) (ht : AtZero t g) :
    AtZero (s + t) (f + g) := by
  unfold AtZero at *
  filter_upwards [hs, ht] with z hs ht using hs.add ht

lemma AtZero.sub (hs : AtZero s f) (ht : AtZero t g) :
    AtZero (s - t) (f - g) := by
  unfold AtZero at *
  filter_upwards [hs, ht] with z hs ht using hs.sub ht

lemma AtZero.mul (hs : AtZero s f) (ht : AtZero t g) :
    AtZero (s * t) (f * g) := by
  unfold AtZero at *
  filter_upwards [self_mem_nhdsWithin, hs, ht] with z hz hs ht using hs.mul ht hz

lemma HasSumAt.part (hs : s.HasSumAt z x) (hz : z ≠ 0) :
    HasSumAt s.powerSeriesPart z (z ^ (-s.order) * x) := by
  have eq : HahnSeries.single (-s.order) 1 * s = (s.powerSeriesPart : ℂ⸨X⸩) := by
    nth_rw 2 [← single_order_mul_powerSeriesPart s]
    rw [← mul_assoc, single_mul_single]
    simp
  simpa [eq] using (HasSumAt.single (-s.order) 1).mul hs hz

lemma hasSumAt_zero (s : ℂ⸨X⸩) : HasSumAt s 0 (s.coeff 0) := by
  simpa [HasSumAt] using hasSum_single (f := fun i => s.coeff i * 0 ^ i) 0
    (fun i h => by rw [zero_zpow _ h, mul_zero])

lemma Represents.normal (hs : Represents s r f) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 r) ∧
      EqOn f (fun z => z ^ s.order * g z) (punctured r) ∧
      g 0 = s.coeff s.order := by
  classical
  let g z := if z = 0 then s.coeff s.order else z ^ (-s.order) * f z
  refine ⟨g, ?_, ?_, ite_eq_left rfl⟩
  · apply analyticOnNhd_ball_of_hasSum (a := fun n => PowerSeries.coeff n s.powerSeriesPart)
    intro z hz
    simp only [sub_zero, ← hasSumAt_coe]
    by_cases h : z = 0
    · subst z
      simp only [g, ite_eq_left]
      have : (s.powerSeriesPart : ℂ⸨X⸩).coeff 0 = s.coeff s.order := by
        rw [show (0:ℤ) = ↑(0:ℕ) from rfl, coeff_coe_powerSeries, powerSeriesPart_coeff]
        simp
      rw [← this]
      exact hasSumAt_zero _
    · simp only [g, ite_eq_right h]
      exact (hs h (by simpa using hz)).part h
  · intro z hz
    simp [g, hz.1, mul_inv_cancel_left₀ (zpow_ne_zero _ hz.1)]

lemma AtZero.normal (hs : AtZero s f) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      f =ᶠ[𝓝[≠] 0] (fun z => z ^ s.order * g z) ∧
      g 0 = s.coeff s.order := by
  obtain ⟨r, hr, h⟩ := hs.exists_represents
  obtain ⟨g, hg, e, h₀⟩ := h.normal
  exact ⟨g, hg _ (mem_ball_self hr), e.eventuallyEq_of_mem (punctured_mem hr), h₀⟩

lemma AtZero.eventuallyEq (hs : AtZero s f) (ht : AtZero s g) :
    f =ᶠ[𝓝[≠] 0] g :=
  (Eventually.and hs ht).mono fun _ h => h.1.unique h.2

lemma AtZero.meromorphicAt (hs : AtZero s f) : MeromorphicAt f 0 := by
  obtain ⟨g, hg, e, -⟩ := hs.normal
  exact (((MeromorphicAt.id _).zpow s.order).mul hg.meromorphicAt).congr e.symm

lemma AtZero.orderTop (hs : AtZero s f) :
    s.orderTop = meromorphicOrderAt f 0 := by
  by_cases h : s = 0
  · subst s
    rw [orderTop_zero]
    exact (meromorphicOrderAt_eq_top_iff.mpr (hs.eventuallyEq .zero)).symm
  obtain ⟨g, hg, e, h₀⟩ := hs.normal
  rw [← order_eq_orderTop_of_ne_zero h]
  symm
  refine (meromorphicOrderAt_eq_int_iff hs.meromorphicAt).mpr
    ⟨g, hg, h₀ ▸ coeff_order_eq_zero.not.mpr h, ?_⟩
  simpa [EventuallyEq, smul_eq_mul] using e

lemma AtZero.unique (hs : AtZero s f) (ht : AtZero t f) : s = t := by
  have := (hs.sub ht).orderTop
  simpa [meromorphicOrderAt_eq_top_iff, sub_eq_zero] using this

lemma Represents.unique (hs : Represents s r f) (ht : Represents t r f) (hr : 0 < r) :
    s = t :=
  (hs.atZero hr).unique (ht.atZero hr)

lemma Represents.analyticOnNhd (hs : Represents s r f) :
    AnalyticOnNhd ℂ f (punctured r) := by
  obtain ⟨g, hg, e, -⟩ := hs.normal
  intro z hz
  refine AnalyticAt.congr ?_ (e.symm.eventuallyEq_of_mem (isOpen_punctured.mem_nhds hz))
  exact (analyticAt_id.zpow hz.1).mul (hg _ (by simpa using hz.2))

lemma Represents.differentiableOn (hs : Represents s r f) :
    DifferentiableOn ℂ f (punctured r) := hs.analyticOnNhd.differentiableOn

lemma Represents.taylor (hf : DifferentiableOn ℂ f (ball 0 r)) :
    Represents (taylorSeries 0 f) r f := by
  intro z _ hz
  rw [hasSumAt_coe]
  simpa using hasSum_taylorSeries hf (z := z) (by simpa using hz)

lemma AtZero.taylor (hf : AnalyticAt ℂ f 0) :
    AtZero (taylorSeries 0 f) f := by
  filter_upwards [(eventually_hasSum_taylorSeries hf).filter_mono nhdsWithin_le_nhds]
    with z hz
  simpa [hasSumAt_coe] using hz

lemma exists_represents (hf : MeromorphicAt f 0)
    (hd : DifferentiableOn ℂ f (punctured r)) :
    ∃ s, Represents s r f := by
  obtain ⟨n, h⟩ := hf
  simp only [sub_zero, smul_eq_mul] at h
  have d : DifferentiableOn ℂ (fun z => z ^ n * f z) (ball 0 r) := by
    intro z hz
    by_cases h₀ : z = 0
    · subst z; exact h.differentiableAt.differentiableWithinAt
    · have hmem : z ∈ punctured r := ⟨h₀, by simpa using hz⟩
      exact ((differentiableAt_id.pow _).mul
        (hd.differentiableAt (isOpen_punctured.mem_nhds hmem))).differentiableWithinAt
  refine ⟨_, ((Represents.single (-(n:ℤ)) 1).mul (.taylor d)).congr ?_⟩
  intro z hz
  simp [inv_mul_cancel_left₀ (pow_ne_zero n hz.1)]

lemma exists_atZero (hf : MeromorphicAt f 0) : ∃ s, AtZero s f := by
  obtain ⟨n, h⟩ := hf
  simp only [sub_zero, smul_eq_mul] at h
  refine ⟨_, ((AtZero.single (-(n:ℤ)) 1).mul (.taylor h)).congr ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp [inv_mul_cancel_left₀ (pow_ne_zero n (show z ≠ 0 from hz))]

lemma AtZero.represents (hs : AtZero s f) (hd : DifferentiableOn ℂ f (punctured r)) :
    Represents s r f := by
  intro z hz hz'
  obtain ⟨t, ht⟩ := LaurentSeries.exists_represents hs.meromorphicAt hd
  rw [hs.unique (ht.atZero ((norm_nonneg z).trans_lt hz'))]
  exact ht hz hz'

lemma AtZero.eventually_ne (hs : AtZero s f) (hn : s ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), f z ≠ 0 :=
  (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hs.meromorphicAt).mp <| by
    rw [← hs.orderTop]
    simpa

lemma AtZero.inv (hs : AtZero s f) : AtZero s⁻¹ f⁻¹ := by
  by_cases hn : s = 0
  · subst s
    rw [inv_zero]
    exact AtZero.zero.congr <| (hs.eventuallyEq .zero).mono fun z hz => by simp [hz]
  obtain ⟨t, ht⟩ := exists_atZero hs.meromorphicAt.inv
  have : t * s = 1 := (ht.mul hs).unique <| AtZero.one.congr <|
    (hs.eventually_ne hn).mono fun z hz => by simp [hz]
  rwa [← eq_inv_of_mul_eq_one_left this]

lemma Represents.inv (hs : Represents s r f) (hne : ∀ z ∈ punctured r, f z ≠ 0) :
    Represents s⁻¹ r f⁻¹ := by
  intro z hz h
  exact (hs.atZero ((norm_nonneg z).trans_lt h)).inv.represents
    (hs.differentiableOn.inv hne) hz h

lemma meromorphicAt_of_moderate
    (hd : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ f z)
    (n : ℕ) (C : ℝ)
    (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖z‖ ^ n * ‖f z‖ ≤ C) :
    MeromorphicAt f 0 := by
  refine ⟨n+1, ?_⟩
  simp only [sub_zero, smul_eq_mul]
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · exact hd.mono fun _ h => (differentiableAt_id.pow _).mul h
  · unfold ContinuousAt
    simp only [zero_pow (Nat.succ_ne_zero _), zero_mul]
    refine squeeze_zero_norm' (a := fun z => ‖z‖ * C) ?_ ?_
    · apply eventually_nhdsWithin_iff.mp at h
      filter_upwards [h] with z hz
      by_cases e : z = 0
      · simp [e]
      rw [norm_mul, norm_pow, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (hz e) (norm_nonneg _)
    · simpa using (tendsto_id (x := 𝓝 (0:ℂ))).norm.mul_const C

lemma exists_represents_of_moderate (hr : 0 < r) (hd : DifferentiableOn ℂ f (punctured r))
    (n : ℕ) (C : ℝ) (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖z‖ ^ n * ‖f z‖ ≤ C) :
    ∃ s, Represents s r f := by
  refine exists_represents (meromorphicAt_of_moderate ?_ n C h) hd
  filter_upwards [punctured_mem hr] with _ hz
  exact hd.differentiableAt (isOpen_punctured.mem_nhds hz)

/-- Sum if it exists; zero otherwise. -/
def sumAt (s : ℂ⸨X⸩) (z : ℂ) : ℂ := ∑' n, s.coeff n * z ^ n

lemma HasSumAt.sumAt (hs : HasSumAt s z x) : s.sumAt z = x := HasSum.tsum_eq hs

lemma Represents.canonical (hs : Represents s r f) : Represents s r s.sumAt :=
  hs.congr fun _ h => (hs h.1 h.2).sumAt.symm

lemma AtZero.canonical (hs : AtZero s f) : AtZero s s.sumAt :=
  hs.congr (Eventually.mono hs fun _ h => h.sumAt.symm)

variable {e : ℕ+}

lemma Represents.expand (hs : Represents s (r ^ (e:ℕ)) f) :
    Represents (LaurentSeries.expand e s) r (fun z => f (z ^ (e:ℕ))) := by
  intro z hz h
  rw [hasSumAt_expand]
  apply hs (pow_ne_zero _ hz)
  rw [norm_pow]
  exact pow_lt_pow_left₀ h (norm_nonneg _) e.pos.ne'

lemma Represents.of_expand (hs : Represents (LaurentSeries.expand e s) r f) (hr : 0 ≤ r) :
    Represents s (r ^ (e:ℕ)) s.sumAt := by
  intro z hz h
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z e.pos
  have hw : w ≠ 0 := by
    rintro rfl
    exact hz (zero_pow e.pos.ne')
  rw [norm_pow] at h
  have := hs hw (lt_of_pow_lt_pow_left₀ _ hr h)
  rw [hasSumAt_expand] at this
  rwa [this.sumAt]

/-! ### Differentiation -/

lemma coeff_derivative_complex (s : ℂ⸨X⸩) (n : ℤ) :
    (derivative ℂ s).coeff n = (n+1 : ℂ) * s.coeff (n+1) := by
  simp [derivative_apply, hasseDeriv_coeff, zsmul_eq_mul]

lemma derivative_complex_coe (p : ℂ⟦X⟧) :
    derivative ℂ (p : ℂ⸨X⸩) = PowerSeries.derivative p := by
  ext n
  rw [coeff_derivative_complex]
  rcases le_or_gt 0 n with h | h
  · lift n to ℕ using h
    rw [← Nat.cast_succ, coeff_coe_powerSeries, coeff_coe_powerSeries, PowerSeries.coeff_derivative]
    push_cast
    ring
  · rw [(hasOrder_coe _).coeff_eq_zero h]
    rcases lt_or_eq_of_le (show n ≤ -1 by omega) with h | rfl
    · rw [(hasOrder_coe _).coeff_eq_zero (by omega), mul_zero]
    · simp

lemma derivative_complex_shift (i : ℤ) (s : ℂ⸨X⸩) :
    derivative ℂ (single i 1 * s) =
      single (i - 1) (i:ℂ) * s + single i 1 * derivative ℂ s := by
  ext n
  simp only [coeff_add, coeff_derivative_complex, coeff_single_mul]
  rw [show n-(i-1) = n+1-i by omega, show n-i+1 = n+1-i by omega]
  push_cast
  ring

lemma AtZero.derivative (hs : AtZero s f) : AtZero (derivative ℂ s) (deriv f) := by
  obtain ⟨g, hg, e, -⟩ := hs.normal
  generalize s.order = i at e
  have tg := AtZero.taylor hg
  have eq := hs.unique (((AtZero.single i 1).mul tg).congr (by simpa [EventuallyEq] using e.symm))
  rw [eq, derivative_complex_shift, derivative_complex_coe, ← taylorSeries_deriv]
  refine (((AtZero.single _ _).mul tg).add
    ((AtZero.single i 1).mul (.taylor hg.deriv))).congr ?_
  filter_upwards [eventually_eventually_nhdsWithin.mpr e, self_mem_nhdsWithin,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z dz hz hg
  have d := (hasDerivAt_zpow i z (Or.inl hz)).mul hg.differentiableAt.hasDerivAt
  rw [isClosed_singleton.isOpen_compl.nhdsWithin_eq hz] at dz
  simpa using (d.congr_of_eventuallyEq dz).deriv.symm

lemma Represents.derivative (hs : Represents s r f) :
    Represents (derivative ℂ s) r (deriv f) := by
  intro z hz h
  exact (hs.atZero ((norm_nonneg z).trans_lt h)).derivative.represents
    (fun w hw => (hs.analyticOnNhd w hw).deriv.differentiableAt.differentiableWithinAt) hz h

/-! ### Convergent meromorphic germs -/

/-- Convergence in some punctured neighborhood. -/
def Converges (s : ℂ⸨X⸩) : Prop := AtZero s s.sumAt

lemma AtZero.converges (hs : AtZero s f) : Converges s := hs.canonical

lemma Converges.atZero (hs : Converges s) : AtZero s s.sumAt := hs

lemma Converges.derivative (hs : Converges s) : Converges (derivative ℂ s) :=
  hs.atZero.derivative.converges

/-- Subfield of convergent Laurent series. -/
def convergentField : Subfield ℂ⸨X⸩ where
  carrier := {s | s.Converges}
  zero_mem' := AtZero.zero.converges
  one_mem' := AtZero.one.converges
  add_mem' {_ _} hs ht := (AtZero.add hs ht).converges
  neg_mem' {_} hs := (AtZero.neg hs).converges
  mul_mem' {_ _} hs ht := (AtZero.mul hs ht).converges
  inv_mem' {_} hs := (AtZero.inv hs).converges

lemma mem_convergentField : s ∈ convergentField ↔ s.Converges := Iff.rfl

/-- Primitive for Euler derivative, skipping constant coefficient. -/
def eulerPrim (s : ℂ⸨X⸩) : ℂ⸨X⸩ :=
  ⟨fun n => s.coeff n / n, s.isPWO_support.mono <| by
    intro i hi
    exact fun h => hi (by change s.coeff i / i = 0; rw [h, zero_div])⟩

lemma coeff_eulerPrim (s : ℂ⸨X⸩) (n : ℤ) :
    s.eulerPrim.coeff n = s.coeff n / n := rfl

lemma eulerPrim_eqn (s : ℂ⸨X⸩) :
    single (1:ℤ) 1 * derivative ℂ s.eulerPrim = s - single 0 (s.coeff 0) := by
  ext n
  rw [coeff_single_mul, coeff_derivative_complex, coeff_eulerPrim, sub_add_cancel,
    coeff_sub, coeff_single]
  push_cast
  by_cases hn : n = 0
  · subst n; simp
  · have : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    simp [hn]
    field_simp

lemma Converges.eulerPrim (hs : Converges s) : Converges s.eulerPrim := by
  unfold Converges AtZero HasSumAt at *
  filter_upwards [hs] with z hz
  apply Summable.hasSum
  refine hz.summable.norm.of_norm_bounded fun n => ?_
  rw [coeff_eulerPrim, div_mul_eq_mul_div, norm_div]
  by_cases hn : n = 0
  · subst n; simp
  · refine div_le_self (norm_nonneg _) ?_
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hn

lemma HasSumAt.of_norm_le (hs : HasSumAt s z x) {w : ℂ} (hw : ‖w‖ ≤ ‖z‖) :
    HasSumAt s w (s.sumAt w) := by
  by_cases hz : w = 0
  · subst w; rw [(hasSumAt_zero s).sumAt]; exact hasSumAt_zero _
  have hz' : z ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hz).trans_le hw)
  let p := s.powerSeriesPart
  have tsum : Summable (fun n => PowerSeries.coeff n p * w ^ n) := by
    refine ((hasSumAt_coe p).mp (hs.part hz')).summable.norm.of_norm_bounded fun n => ?_
    simp only [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) (norm_nonneg _)
  have h := (HasSumAt.single s.order 1).mul ((hasSumAt_coe _).mpr tsum.hasSum) hz
  dsimp [p] at h
  rw [single_order_mul_powerSeriesPart] at h
  rwa [h.sumAt]

lemma HasSumAt.represents (hs : HasSumAt s z x) : Represents s ‖z‖ s.sumAt :=
  fun _ _ h => hs.of_norm_le h.le

lemma HasSumAt.converges (hs : HasSumAt s z x) (hz : z ≠ 0) : Converges s :=
  (hs.represents.atZero (norm_pos_iff.mpr hz)).converges

end LaurentSeries
