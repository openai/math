module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Syntax
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.DiskConvergence
public import OAI.NumberTheory.Transcendence.Curves.Taylor.RationalGrowth
import Mathlib.RingTheory.HahnSeries.Summable

/-!
# Diagonal substitution on Puiseux and Cauchy extraction

Along a bias: (s,z) = (u X^e, X). Here z denotes the second
Puiseux slot, already a root variable.

Technical theme: `HasSum` is for all sums, infinite as well as
finite. For finite sums we can freely interoperate with analytic
methods, e.g. change of variables.

Builds especially on Puiseux.Basic (e.g., splitPair argument)
and RationalGrowth.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds

open Function Filter VolumeComparison LaurentSeries Curves.DiskEstimates

variable {K : Type} [NormedField K]

section

open Polynomial

variable [IsAlgClosed K]

lemma fin_cauchy (av : Averaging K)
    {ι : Type} {s : Finset ι} {w : ι → ℤ} {c : ι → K} {M : ℝ} {i : ι}
    (inj : Set.InjOn w s) (hi : i ∈ s)
    (h : ∀ t : K, ‖t‖ = 1 → ‖∑ j ∈ s, c j * t ^ w j‖ ≤ M) :
    ‖c i‖ ≤ M := by
  obtain ⟨b, hb⟩ := (s.finite_toSet.image w).bddBelow
  let d j := (w j - b).toNat
  have de j (hj : j ∈ s) : (d j : ℤ) = w j - b :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hb ⟨j,hj,rfl⟩))
  let P := ∑ j ∈ s, monomial (d j) (c j)
  have coeff : P.coeff (d i) = c i := by
    change (lcoeff K _ P) = _
    rw [map_sum, Finset.sum_eq_single_of_mem i hi, lcoeff_apply, coeff_monomial, ite_eq_left rfl]
    intro j hj ne
    rw [lcoeff_apply, coeff_monomial, ite_eq_right]
    intro e
    apply ne
    apply inj hj hi
    apply sub_left_inj (a := b) |>.mp
    rw [← de _ hj, ← de _ hi, e]
  have bound t (ht : ‖t‖ = ‖(1 : K)‖) : ‖P.eval t‖ ≤ M := by
    rw [norm_one] at ht
    have ne := norm_pos_iff.mp (ht.symm ▸ zero_lt_one)
    have ev : P.eval t = (∑ j ∈ s, c j * t ^ w j) / t ^ b := by
      rw [eval_finsetSum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j hj => by
        rw [eval_monomial, ← zpow_natCast, de _ hj, zpow_sub₀ ne, ← mul_div_assoc]
    rw [ev, norm_div, norm_zpow, ht, one_zpow, div_one]
    exact h _ ht
  simpa [coeff] using norm_coeff_mul_norm_pow_le av P 1 bound (d i)

public lemma reads_cauchy [CompleteSpace K] (av : Averaging K)
    {f : K⸨X⸩} {x : K} {M : ℝ}
    (hx : Reads f x) (h : ∀ y, ‖y‖ = ‖x‖ → ‖here f y‖ ≤ M) (i : ℤ) :
    ‖f.coeff i‖ * ‖x‖ ^ i ≤ M := by
  have unif := tendstoUniformlyOn_tsum hx.summable (s := {y : K | ‖y‖ = ‖x‖})
    (f := fun i y => f.coeff i * y ^ i) (by
      intro i y hy
      change ‖y‖ = ‖x‖ at hy
      simp [hy])
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨s, hs, hi⟩ := ((Metric.tendstoUniformlyOn_iff.mp unif ε hε).and
    (eventually_finset_mem_atTop i)).exists
  rw [← norm_zpow, ← norm_mul]
  refine fin_cauchy av (c := fun j => f.coeff j * x ^ j) injective_id.injOn hi ?_
  intro t ht
  simp only [id_eq, mul_assoc, ← mul_zpow]
  have e : ‖x * t‖ = ‖x‖ := by simp [ht]
  rw [← dist_zero_right, dist_comm]
  refine (dist_triangle _ (here f (x * t)) _).trans (add_le_add ?_ (hs _ e).le)
  rw [dist_zero_left]
  exact h _ e

end

local notation "Ix" => (Bool → ℤ)

/-- Exponent along the bias substitution. -/
@[expose] public def grain (e : ℕ+) (i : Ix) : ℤ := e.val * i true + i false

public lemma weight_grain (e : ℕ+) (i : Ix) :
    weight e i = grain e i / (e.val : ℝ) := by
  rw [weight, grain]
  push_cast
  rw [add_div, mul_div_cancel_left₀ _ (by positivity)]

open HahnSeries

variable {R : Type} [CommRing R] (σ : R →+* K) (e : ℕ+) (u : Kˣ)

lemma grain_strict : StrictMono (grain e) := by
  intro i j h
  unfold grain
  have : 0 < (e.val : ℤ) := by positivity
  rcases (h.le true).eq_or_lt with eq | lt
  · have lt : i false < j false := lt_of_le_of_ne (h.le _) fun eq' => h.ne (by
      ext (_ | _) <;> assumption)
    rw [eq]
    gcongr
  · exact add_lt_add_of_lt_of_le (by gcongr) (h.le _)

lemma finite_fiber (f : Puiseux Bool R) (n) : {i ∈ f.support | grain e i = n}.Finite := by
  by_contra hi
  let j := Set.Infinite.natEmbedding _ hi
  obtain ⟨a,b,ab,h⟩ := f.isPWO_support (fun k => ⟨j k, (j k).property.1⟩)
  have lt : (j a).val < (j b).val :=
    lt_of_le_of_ne h (fun eq => ab.ne (j.injective (Subtype.ext eq)))
  exact (grain_strict e lt).ne ((j a).property.2.trans (j b).property.2.symm)

def mote (f : Puiseux Bool R) (i : Ix) : K⸨X⸩ :=
  single (grain e i) (σ (f.coeff i) * (u:K) ^ i true)

lemma mote_fiber {f i n} (h : (mote σ e u f i).coeff n ≠ 0) :
    i ∈ f.support ∧ grain e i = n := by
  simp [mote, coeff_single] at h
  refine ⟨?_, h.1.symm⟩
  intro z
  exact h.2.1 (by simp [z])

def dust (f : Puiseux Bool R) : SummableFamily ℤ K Ix where
  toFun := mote σ e u f
  isPWO_iUnion_support' := by
    refine (f.isPWO_support.image_of_monotone (grain_strict e).monotone).mono ?_
    intro n hn
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hn
    exact ⟨i, mote_fiber σ e u hi⟩
  finite_co_support' n := (finite_fiber e f n).subset fun _ => mote_fiber σ e u

lemma dust_sum {ι : Type} (v : SummableFamily ℤ K ι) (n) :
    HasSum (fun i => (v i).coeff n) (v.hsum.coeff n) := by
  rw [SummableFamily.coeff_hsum, finsum_eq_sum _ (v.finite_co_support n)]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  by_contra h
  exact hi (Set.Finite.mem_toFinset _ |>.mpr h)

lemma mote_conv (f g : Puiseux Bool R) (i : Ix) (n) :
    HasSum (fun j => (mote σ e u f j * mote σ e u g (i-j)).coeff n)
      ((mote σ e u (f*g) i).coeff n) := by
  have ea j : grain e j + grain e (i-j) = grain e i := by
    simp only [grain, Pi.sub_apply]; ring
  have ua j : (u:K) ^ j true * (u:K) ^ (i-j) true = (u:K) ^ i true := by
    rw [← zpow_add₀ u.ne_zero, Pi.sub_apply, add_sub_cancel]
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [Puiseux.eventually_conv f g i] with s hs
  simp only [mote, single_mul_single, ea, coeff_single]
  split
  · rw [hs.2, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_mul_mul_comm, ua, map_mul]
  · simp

lemma dust_mul (f g) :
    (dust σ e u (f*g)).hsum = (dust σ e u f).hsum * (dust σ e u g).hsum := by
  rw [← SummableFamily.hsum_mul]
  ext n
  have h := Puiseux.splitPair.hasSum_iff.mpr
    (dust_sum ((dust σ e u f).mul (dust σ e u g)) n)
  exact (dust_sum _ n).unique (h.prod_fiberwise fun i => mote_conv σ e u f g i n)

lemma dust_single (i) (c) :
    (dust σ e u (single i c)).hsum = single (grain e i) (σ c * (u:K) ^ i true) := by
  ext n
  have h : HasSum (fun j => (mote σ e u (single i c) j).coeff n)
      ((mote σ e u (single i c) i).coeff n) := by
    refine hasSum_single i fun j ne => ?_
    simp [mote, ne]
  simpa [mote] using (dust_sum (dust σ e u (single i c)) n).unique h

public def bias : Puiseux Bool R →+* K⸨X⸩ where
  toFun f := (dust σ e u f).hsum
  map_mul' := dust_mul σ e u
  map_one' := by
    simpa [grain] using dust_single σ e u 0 1
  map_zero' := by simpa using dust_single σ e u 0 0
  map_add' f g := by
    rw [← SummableFamily.hsum_add]
    congr 1
    apply SummableFamily.ext
    intro i
    change mote σ e u (f+g) i = mote σ e u f i + mote σ e u g i
    simp [mote, add_mul]

public lemma bias_single (i) (c) :
    bias σ e u (single i c) = single (grain e i) (σ c * (u:K) ^ i true) :=
  dust_single ..

public lemma bias_C (c) : bias σ e u (C c) = C (σ c) := by
  simpa [grain] using bias_single σ e u 0 c

variable (f : Puiseux Bool R)

public lemma coeff_bias {n} {s : Finset Ix}
    (h : ∀ i ∈ f.support, grain e i = n → i ∈ s)
    (k : ∀ i ∈ s, grain e i = n) :
    (bias σ e u f).coeff n = ∑ i ∈ s, σ (f.coeff i) * (u:K) ^ i true := by
  change (dust σ e u f).hsum.coeff n = _
  rw [SummableFamily.coeff_hsum_eq_sum_of_subset (t := s)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    change (mote σ e u f i).coeff n = _
    rw [mote, coeff_single, k i hi, ite_eq_left rfl]
  intro i hi
  obtain ⟨a,b⟩ := mote_fiber σ e u hi
  exact h i a b

lemma grain_zero : grain e 0 = 0 := by simp [grain]

public lemma bias_regular (h : ∀ i ∈ f.support, 0 ≤ i) :
    (bias σ e u f).HasOrder 0 ∧ (bias σ e u f).coeff 0 = σ (f.coeff 0) := by
  constructor
  · rw [hasOrder_iff]
    intro n hn
    rw [coeff_bias σ e u f (s := ∅), Finset.sum_empty]
    · intro i hi eq
      exact False.elim (hn.not_ge (grain_zero e ▸ eq ▸ (grain_strict e).monotone (h i hi)))
    · simp
  · rw [coeff_bias σ e u f (s := {0})]
    · simp
    · intro i hi eq
      rw [Finset.mem_singleton]
      by_contra ne
      have := grain_strict e (lt_of_le_of_ne (h i hi) (Ne.symm ne))
      rw [grain_zero, eq] at this
      exact lt_irrefl _ this
    · simp [grain_zero]

lemma grain_ext {i j : Ix} (h : grain e i = grain e j) (h1 : i true = j true) : i = j := by
  rw [grain, grain, h1, add_right_inj] at h
  ext (_ | _) <;> assumption

public theorem bias_cauchy [IsAlgClosed K] (av : Averaging K)
    (i : Ix) {M : ℝ}
    (h : ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖(bias σ e u f).coeff (grain e i)‖ ≤ M) :
    ‖σ (f.coeff i)‖ ≤ M := by
  classical
  let s := insert i (finite_fiber e f (grain e i)).toFinset
  have hs (j) : j ∈ s ↔ j = i ∨ j ∈ f.support ∧ grain e j = grain e i := by
    simp [s]
  have k : ∀ j ∈ s, grain e j = grain e i := by
    intro j hj
    rcases (hs _).mp hj with rfl|h
    · rfl
    exact h.2
  have inj : Set.InjOn (fun j => j true) (s : Set Ix) :=
    fun _ h1 _ h2 => grain_ext e ((k _ h1).trans (k _ h2).symm)
  refine fin_cauchy av (c := fun j => σ (f.coeff j)) inj (Finset.mem_insert_self ..) ?_
  intro t ht
  have := h (Units.mk0 t (norm_ne_zero_iff.mp (by rw [ht]; exact one_ne_zero))) ht
  rw [coeff_bias σ e _ f (fun j hj he => (hs j).mpr (.inr ⟨hj,he⟩)) k] at this
  exact this

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds

open Filter _root_.Topology VolumeComparison Curves.DiskEstimates

open LaurentSeries in
public theorem reads_extract {K : Type}
    [NontriviallyNormedField K] [IsAlgClosed K] [CompleteSpace K]
    {g : K⸨X⸩} (av : Averaging K)
    {d t : ℝ} (lt : d < t)
    (b : ℝ → ℝ) (hb : Continuous b)
    (test : ∀ x : K, Deep d x → -Real.log ‖x‖ < t →
      Reads g x ∧ ‖here g x‖ ≤ Real.exp (b (-Real.log ‖x‖)))
    (i : ℤ) :
    ‖g.coeff i‖ ≤ Real.exp (b d + d * i) := by
  have r := Real.exp_pos (-d)
  let a := Real.exp (-d)
  rw [show b d + d * i = b (-Real.log a) - i * Real.log a by simp [a, mul_comm]]
  have cont : ContinuousAt (fun s => Real.exp (b (-Real.log s) - i * Real.log s)) a := by
    fun_prop (disch := exact r.ne')
  have near : ∀ᶠ s in 𝓝 a, -Real.log s < t :=
    ((Real.continuousAt_log r.ne').neg).eventually (gt_mem_nhds (by simpa using lt))
  refine le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds cont
    (((frequently_norm K r).and_eventually near).mono ?_)
  rintro _ ⟨⟨pos,lt,x,rfl⟩,small⟩
  have good (y) (hy : ‖y‖ = ‖x‖) :=
    test y ⟨norm_pos_iff.mp (hy.symm ▸ pos), hy.symm ▸ lt⟩ (hy.symm ▸ small)
  rw [Real.exp_sub, ← Real.log_zpow, Real.exp_log (zpow_pos pos _),
    le_div_iff₀ (zpow_pos pos _)]
  refine reads_cauchy av (good x rfl).1 (fun y h => ?_) _
  simpa only [h] using (good y h).2

/-- Cauchy down to a threshold, stated in terms of evaluation on a thin
annulus on the punctured disk side. -/
public theorem bias_extract {R K : Type} [CommRing R]
    [NontriviallyNormedField K] [IsAlgClosed K] [CompleteSpace K]
    (σ : R →+* K) (e : ℕ+) (f : Puiseux Bool R)
    (av : Averaging K)
    {d t b : ℝ} (lt : d / e.val < t)
    (test : ∀ u : Kˣ, ‖(u : K)‖ = 1 → ∀ x : K,
      Deep (d / e.val) x → -Real.log ‖x‖ < t →
      Reads (bias σ e u f) x ∧ ‖here (bias σ e u f) x‖ ≤ Real.exp b)
    (i) :
    ‖σ (f.coeff i)‖ ≤ Real.exp (b + d * weight e i) := by
  refine bias_cauchy σ e f av i (fun u hu => ?_)
  rw [weight_grain, ← mul_div_assoc, ← div_mul_eq_mul_div]
  exact reads_extract av lt (fun _ => b) continuous_const (test u hu) _

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds
