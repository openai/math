module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Compactness.Compact

/-!
# Elementary calculus of asymptotic L² estimates

`B2 l μ f` says "uniformly bounded in L² as the parameter varies along l".
`B2 l μ f True` says "null in L²".

These are our workhorses in the spectral gap argument. Since all our functions are
concrete (usually continuous), we don't pass to a quotient by a.e. equality.

We use ultralimits for convenience (e.g., the correlation `corr` between two such
families is always well-defined).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.Scene.Gap

open MeasureTheory Set Function Filter Topology
open scoped ENNReal

variable {ι X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

def energy (μ : Measure X) (f : X → E) := ∫ x, ‖f x‖ ^ 2 ∂μ

def pairing (μ : Measure X) (f g : X → ℝ) := ∫ x, f x * g x ∂μ

lemma energy_nonneg (μ : Measure X) (f : X → E) : 0 ≤ energy μ f :=
  integral_nonneg (fun _ ↦ sq_nonneg _)

variable {μ ν : Measure X}

lemma energy_real (μ : Measure X) (f : X → ℝ) : energy μ f = ∫ x, f x ^ 2 ∂μ := by
  simp [energy, Real.norm_eq_abs]

@[simp]
lemma pairing_self (μ : Measure X) (f : X → ℝ) : pairing μ f f = energy μ f := by
  simp [energy_real, pairing, pow_two]

lemma pairing_comm (μ : Measure X) (f g : X → ℝ) : pairing μ f g = pairing μ g f := by
  simp [pairing, mul_comm]

lemma pairing_abs {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |pairing μ f g| ≤ √(energy μ f) * √(energy μ g) := by
  rw [pairing, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa [norm_mul, Real.sqrt_eq_rpow, energy] using
    (integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (f := f) (g := g) (μ := μ) (by simpa) (by simpa))

lemma tendsto_ultra_of_abs {l : Ultrafilter ι} {f : ι → ℝ} {C : ℝ}
    (h : ∀ᶠ i in l, |f i| ≤ C) : Tendsto f l (𝓝 (limUnder l f)) := by
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map f)
    (show Icc (-C) C ∈ l.map f from h.mono fun _ hi ↦ abs_le.mp hi)
  have hh : Tendsto f l (𝓝 x) := hx
  rwa [hh.limUnder_eq]

lemma energy_mono_measure {f : X → E} (hle : ν ≤ μ) (hf : MemLp f 2 μ) :
    energy ν f ≤ energy μ f :=
  integral_mono_measure hle (.of_forall fun _ ↦ sq_nonneg _) hf.norm.integrable_sq

lemma energy_le_mul {F : Type*} [NormedAddCommGroup F]
    {f : X → E} {g : X → F} (hg : MemLp g 2 μ)
    (C : ℝ) (hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖g x‖) :
    energy μ f ≤ C^2 * energy μ g := by
  rw [energy, energy, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
    (hg.norm.integrable_sq.const_mul _) ?_
  filter_upwards [hle] with x hx
  rw [← mul_pow]; gcongr

lemma energy_add_le {f g : X → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    energy μ (fun x ↦ f x + g x) ≤ 2 * (energy μ f + energy μ g) := by
  unfold energy
  rw [← integral_add hf.norm.integrable_sq hg.norm.integrable_sq, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
    ((hf.norm.integrable_sq.add hg.norm.integrable_sq).const_mul _) ?_
  filter_upwards with x
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr (norm_add_le _ _)).trans
    (by nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)])

/-! ### Ultralimit -/

def level (l : Ultrafilter ι) (μ : Measure X) (f : ι → X → E) :=
  limUnder l (fun i ↦ energy μ (f i))

def corr (l : Ultrafilter ι) (μ : Measure X) (f g : ι → X → ℝ) :=
  limUnder l (fun i ↦ pairing μ (f i) (g i))

structure B2 (l : Ultrafilter ι) (μ : Measure X) (f : ι → X → E)
    (small : Prop := False) : Prop where
  mem (i : ι) : MemLp (f i) 2 μ
  tendsto : Tendsto (fun i ↦ energy μ (f i)) l (𝓝 (level l μ f))
  eq_zero' : small → level l μ f = 0

@[simp]
lemma corr_self (l : Ultrafilter ι) (μ : Measure X) (f : ι → X → ℝ) :
    corr l μ f f = level l μ f := by simp [corr, level]

lemma corr_comm (l : Ultrafilter ι) (μ : Measure X) (f g : ι → X → ℝ) :
    corr l μ f g = corr l μ g f := by simp [corr, pairing_comm]

variable {l : Ultrafilter ι} {s s' s'' : Prop}
namespace B2

section
variable {f g : ι → X → E}

lemma bound (h : B2 l μ f s) : B2 l μ f :=
  ⟨h.mem, h.tendsto, False.elim⟩

lemma nonneg (h : B2 l μ f s) : 0 ≤ level l μ f :=
  ge_of_tendsto' h.tendsto (fun _ ↦ energy_nonneg ..)

lemma eq_zero (h : B2 l μ f True) : level l μ f = 0 := h.eq_zero' trivial

lemma tendsto_zero (h : B2 l μ f True) :
    Tendsto (fun i ↦ energy μ (f i)) l (𝓝 0) := h.eq_zero ▸ h.tendsto

lemma small (h : B2 l μ f s) (hz : level l μ f = 0) :
    B2 l μ f True := ⟨h.mem, h.tendsto, fun _ ↦ hz⟩

lemma of_bound (hm : ∀ i, MemLp (f i) 2 μ)
    {C : ℝ} (h : ∀ᶠ i in l, energy μ (f i) ≤ C) : B2 l μ f :=
  ⟨hm, tendsto_ultra_of_abs (C := C)
    (h.mono fun i hi ↦ by rwa [abs_of_nonneg (energy_nonneg ..)]), False.elim⟩

lemma of_le (hm : ∀ i, MemLp (f i) 2 μ) {a : ι → ℝ} {c : ℝ}
    (ha : Tendsto a l (𝓝 c)) (h : ∀ᶠ i in l, energy μ (f i) ≤ a i)
    (hz : s → c ≤ 0) : B2 l μ f s := by
  obtain ⟨C,hC⟩ := exists_gt c
  have hb := of_bound hm
    (h.mp ((ha.eventually (gt_mem_nhds hC)).mono fun _ hc he ↦ he.trans hc.le))
  exact ⟨hm, hb.tendsto, fun hs ↦ le_antisymm
    ((le_of_tendsto_of_tendsto hb.tendsto ha h).trans (hz hs)) hb.nonneg⟩

lemma of_tendsto (hm : ∀ i, MemLp (f i) 2 μ) {c : ℝ}
    (hc : Tendsto (fun i ↦ energy μ (f i)) l (𝓝 c)) (hz : s → c = 0) :
    B2 l μ f s :=
  of_le hm hc (.of_forall fun _ ↦ le_rfl) (fun h ↦ (hz h).le)

lemma of_zero (hm : ∀ i, MemLp (f i) 2 μ)
    (hc : Tendsto (fun i ↦ energy μ (f i)) l (𝓝 0)) :
    B2 l μ f True := of_tendsto hm hc (fun _ ↦ rfl)

lemma fixed {f : X → E} (hm : MemLp f 2 μ) :
    B2 l μ (fun _ ↦ f) :=
  of_tendsto (fun _ ↦ hm) tendsto_const_nhds False.elim

lemma zero : B2 l μ (fun _ _ ↦ (0 : E)) s :=
  of_tendsto (fun _ ↦ MemLp.zero) tendsto_const_nhds (fun _ ↦ by simp [energy])

lemma of_le_mul_ae (hf : B2 l μ f s) {F : Type*} [NormedAddCommGroup F]
    {g : ι → X → F} (C : ℝ)
    (hm : ∀ i, AEStronglyMeasurable (g i) μ)
    (hle : ∀ i, ∀ᵐ x ∂μ, ‖g i x‖ ≤ C * ‖f i x‖) :
    B2 l μ g s :=
  of_le (fun i ↦ (hf.mem i).of_le_mul (hm i) (hle i))
    (hf.tendsto.const_mul (C^2))
    (.of_forall fun i ↦ energy_le_mul (hf.mem i) C (hle i))
    (fun hs ↦ by rw [hf.eq_zero' hs, mul_zero])

lemma of_le_mul (hf : B2 l μ f s) {F : Type*} [NormedAddCommGroup F]
    {g : ι → X → F} (C : ℝ)
    (hm : ∀ i, AEStronglyMeasurable (g i) μ)
    (hle : ∀ i x, ‖g i x‖ ≤ C * ‖f i x‖) :
    B2 l μ g s :=
  hf.of_le_mul_ae C hm (fun i ↦ .of_forall (hle i))

lemma norm (hf : B2 l μ f s) : B2 l μ (fun i x ↦ ‖f i x‖) s :=
  hf.of_le_mul 1 (fun i ↦ (hf.mem i).aestronglyMeasurable.norm) (by simp)

lemma add (hf : B2 l μ f s) (hg : B2 l μ g s) :
    B2 l μ (fun i x ↦ f i x + g i x) s :=
  of_le (fun i ↦ (hf.mem i).add (hg.mem i))
    ((hf.tendsto.add hg.tendsto).const_mul 2)
    (.of_forall fun i ↦ energy_add_le (hf.mem i) (hg.mem i))
    (fun hs ↦ by simp [hf.eq_zero' hs, hg.eq_zero' hs])

lemma neg (hf : B2 l μ f s) :
    B2 l μ (fun i x ↦ -f i x) s :=
  hf.of_le_mul 1 (fun i ↦ (hf.mem i).aestronglyMeasurable.neg) (by simp)

lemma sub (hf : B2 l μ f s) (hg : B2 l μ g s) :
    B2 l μ (fun i x ↦ f i x - g i x) s := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma congr (hf : B2 l μ f s) (he : ∀ i x, f i x = g i x) : B2 l μ g s :=
  (show f = g from funext fun _ ↦ funext (he _)) ▸ hf

lemma sum {J : Type*} {f : J → ι → X → E}
    {t : Finset J} (h : ∀ j ∈ t, B2 l μ (f j) s) :
    B2 l μ (fun i x ↦ ∑ j ∈ t, f j i x) s := by
  classical
  induction t using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (zero (E := E) (l := l) (μ := μ) (s := s))
  | @insert j t hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

lemma mono_measure (hf : B2 l μ f s) (hle : ν ≤ μ) :
    B2 l ν f s :=
  of_le (fun i ↦ (hf.mem i).mono_measure hle) hf.tendsto
    (.of_forall fun i ↦ energy_mono_measure hle (hf.mem i)) (fun hs ↦ (hf.eq_zero' hs).le)

lemma level_mono_measure (hf : B2 l μ f s) (hle : ν ≤ μ) :
    level l ν f ≤ level l μ f :=
  le_of_tendsto_of_tendsto' (hf.mono_measure hle).tendsto hf.tendsto
    (fun i ↦ energy_mono_measure hle (hf.mem i))

lemma restrict (hf : B2 l μ f s) (t : Set X) : B2 l (μ.restrict t) f s :=
  hf.mono_measure Measure.restrict_le_self

lemma smul_measure (hf : B2 l μ f s) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    B2 l (c • μ) f s := by
  refine of_tendsto (fun i ↦ (hf.mem i).smul_measure hc)
    (c := c.toReal * level l μ f) ?_ (fun hs ↦ by rw [hf.eq_zero' hs, mul_zero])
  simpa [energy, integral_smul_measure] using hf.tendsto.const_mul c.toReal

lemma reindex {κ : Type*} {m : Ultrafilter κ} (hf : B2 l μ f s)
    {j : κ → ι} (hj : Tendsto j m l) :
    B2 m μ (fun n ↦ f (j n)) s :=
  of_tendsto (fun _ ↦ hf.mem _) (hf.tendsto.comp hj) hf.eq_zero'

end

end B2

lemma energy_indicator {t : Set X} (ht : MeasurableSet t) (f : X → E) :
    energy μ (t.indicator f) = energy (μ.restrict t) f := by
  rw [energy,energy, ← integral_indicator ht]
  congr 1
  ext x
  by_cases hx : x ∈ t <;> simp [hx]

lemma B2.to_indicator {t : Set X} {f : ι → X → E}
    (hf : B2 l (μ.restrict t) f s) (ht : MeasurableSet t) :
    B2 l μ (fun i ↦ t.indicator (f i)) s :=
  B2.of_tendsto (fun i ↦ (memLp_indicator_iff_restrict ht).mpr (hf.mem i))
    (by simpa only [energy_indicator ht] using hf.tendsto) hf.eq_zero'

variable {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y}

lemma integral_comp {q : Y → X} (h : MeasurePreserving q ρ μ)
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫ y, f (q y) ∂ρ = ∫ x, f x ∂μ := by
  rw [← h.map_eq] at hf ⊢
  rw [integral_map h.measurable.aemeasurable hf]

lemma energy_comp {q : Y → X} (h : MeasurePreserving q ρ μ)
    {f : X → E} (hf : AEStronglyMeasurable f μ) :
    energy ρ (fun y ↦ f (q y)) = energy μ f :=
  integral_comp h (hf.norm.pow 2)

namespace B2

lemma comp_var {f : ι → X → E} (hf : B2 l μ f s)
    {q : ι → Y → X} (hq : ∀ i, MeasurePreserving (q i) ρ μ) :
    B2 l ρ (fun i y ↦ f i (q i y)) s :=
  of_tendsto (fun i ↦ (hf.mem i).comp_measurePreserving (hq i))
    (hf.tendsto.congr (fun i ↦ (energy_comp (hq i) (hf.mem i).aestronglyMeasurable).symm)) hf.eq_zero'

lemma comp {f : ι → X → E} (hf : B2 l μ f s)
    {q : Y → X} (hq : MeasurePreserving q ρ μ) :
    B2 l ρ (fun i y ↦ f i (q y)) s :=
  hf.comp_var (fun _ ↦ hq)

/-! ### Correlation -/

variable {f g k : ι → X → ℝ}

lemma integrable_pair (hf : B2 l μ f s) (hg : B2 l μ g s') (i) :
    Integrable (fun x ↦ f i x * g i x) μ := (hf.mem i).integrable_mul (hg.mem i)

lemma tendsto_pair (hf : B2 l μ f s) (hg : B2 l μ g s') :
    Tendsto (fun i ↦ pairing μ (f i) (g i)) l (𝓝 (corr l μ f g)) := by
  obtain ⟨C,hC⟩ := exists_gt (√(level l μ f) * √(level l μ g))
  apply tendsto_ultra_of_abs (C := C)
  filter_upwards [(hf.tendsto.sqrt.mul hg.tendsto.sqrt).eventually (gt_mem_nhds hC)] with i hi
  exact (pairing_abs (hf.mem i) (hg.mem i)).trans hi.le

lemma corr_abs (hf : B2 l μ f s) (hg : B2 l μ g s') :
    |corr l μ f g| ≤ √(level l μ f) * √(level l μ g) :=
  le_of_tendsto_of_tendsto' (hf.tendsto_pair hg).abs
    (hf.tendsto.sqrt.mul hg.tendsto.sqrt)
    (fun i ↦ pairing_abs (hf.mem i) (hg.mem i))

lemma corr_sq (hf : B2 l μ f s) (hg : B2 l μ g s') :
    corr l μ f g ^ 2 ≤ level l μ f * level l μ g := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hf.corr_abs hg) 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt hf.nonneg, Real.sq_sqrt hg.nonneg] at hh

lemma corr_eq_zero (hf : B2 l μ f s) (hg : B2 l μ g True) :
    corr l μ f g = 0 := by
  simpa [hg.eq_zero] using hf.corr_abs hg

lemma corr_eq_zero' (hf : B2 l μ f True) (hg : B2 l μ g s) :
    corr l μ f g = 0 := by
  rw [corr_comm, hg.corr_eq_zero hf]

lemma corr_add (hf : B2 l μ f s) (hg : B2 l μ g s') (hk : B2 l μ k s'') :
    corr l μ f (fun i x ↦ g i x + k i x) = corr l μ f g + corr l μ f k := by
  apply Tendsto.limUnder_eq
  refine ((hf.tendsto_pair hg).add (hf.tendsto_pair hk)).congr (fun i ↦ ?_)
  simp only [pairing,mul_add]
  exact (integral_add (hf.integrable_pair hg i) (hf.integrable_pair hk i)).symm

lemma corr_sub (hf : B2 l μ f s) (hg : B2 l μ g s') (hk : B2 l μ k s'') :
    corr l μ f (fun i x ↦ g i x - k i x) = corr l μ f g - corr l μ f k := by
  apply Tendsto.limUnder_eq
  refine ((hf.tendsto_pair hg).sub (hf.tendsto_pair hk)).congr (fun i ↦ ?_)
  simp only [pairing,mul_sub]
  exact (integral_sub (hf.integrable_pair hg i) (hf.integrable_pair hk i)).symm

lemma corr_mul (hf : B2 l μ f s) (hg : B2 l μ g s') (c : ℝ) :
    corr l μ f (fun i x ↦ c * g i x) = c * corr l μ f g := by
  apply Tendsto.limUnder_eq
  refine ((hf.tendsto_pair hg).const_mul c).congr (fun i ↦ ?_)
  simp only [pairing, ← integral_const_mul, mul_left_comm]

lemma corr_sum (hf : B2 l μ f s) {J : Type*} {g : J → ι → X → ℝ}
    {t : Finset J} (hg : ∀ j ∈ t, B2 l μ (g j) s') :
    corr l μ f (fun i x ↦ ∑ j ∈ t, g j i x) = ∑ j ∈ t, corr l μ f (g j) := by
  apply Tendsto.limUnder_eq
  refine (tendsto_finsetSum t (fun j hj ↦ hf.tendsto_pair (hg j hj))).congr (fun i ↦ ?_)
  simp only [pairing, Finset.mul_sum]
  rw [integral_finsetSum _ (fun j hj ↦ hf.integrable_pair (hg j hj) i)]

lemma corr_congr (hf : B2 l μ f s) (hg : B2 l μ g s')
    (h : B2 l μ (fun i x ↦ k i x - g i x) True) :
    corr l μ f k = corr l μ f g := by
  have e : k = (fun i x ↦ k i x - g i x + g i x) := by simp
  rw [e, hf.corr_add h hg, hf.corr_eq_zero h, zero_add]

lemma corr_congr' (hf : B2 l μ f s) (hg : B2 l μ g s')
    (h : B2 l μ (fun i x ↦ k i x - f i x) True) :
    corr l μ k g = corr l μ f g := by
  rw [corr_comm, hg.corr_congr hf h, corr_comm]

lemma corr_comp_var (hf : B2 l μ f s) (hg : B2 l μ g s')
    {q : ι → Y → X} (hq : ∀ i, MeasurePreserving (q i) ρ μ) :
    corr l ρ (fun i y ↦ f i (q i y)) (fun i y ↦ g i (q i y)) = corr l μ f g :=
  congrArg (limUnder (l : Filter ι)) (funext fun i ↦
    integral_comp (hq i) (hf.integrable_pair hg i).1)

lemma corr_comp (hf : B2 l μ f s) (hg : B2 l μ g s')
    {q : Y → X} (hq : MeasurePreserving q ρ μ) :
    corr l ρ (fun i y ↦ f i (q y)) (fun i y ↦ g i (q y)) = corr l μ f g :=
  hf.corr_comp_var hg (fun _ ↦ hq)

lemma level_reindex {κ : Type*} {f : ι → X → E} (hf : B2 l μ f s)
    {m : Ultrafilter κ} {j : κ → ι} (hj : Tendsto j m l) :
    level m μ (fun n ↦ f (j n)) = level l μ f :=
  (hf.tendsto.comp hj).limUnder_eq

lemma corr_reindex (hf : B2 l μ f s) (hg : B2 l μ g s')
    {κ : Type*} {m : Ultrafilter κ} {j : κ → ι} (hj : Tendsto j m l) :
    corr m μ (fun n ↦ f (j n)) (fun n ↦ g (j n)) = corr l μ f g :=
  ((hf.tendsto_pair hg).comp hj).limUnder_eq

lemma corr_of_orthogonal (hf : B2 l μ f s) {J : Type*} [Infinite J]
    {g : J → ι → X → ℝ} (hg : ∀ j, B2 l μ (g j))
    (M : ℝ) (hM : ∀ j, level l μ (g j) ≤ M)
    (horth : Pairwise (fun j k ↦ corr l μ (g j) (g k) = 0))
    {c : ℝ} (hc : ∀ j, corr l μ f (g j) = c) : c = 0 := by
  classical
  by_contra hc0
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (level l μ f * M / c^2))
  obtain ⟨t,ht⟩ := Infinite.exists_subset_card_eq J n
  let a := fun i x ↦ ∑ j ∈ t, g j i x
  have ha : B2 l μ a := sum (fun j _ ↦ hg j)
  have haM : level l μ a ≤ n * M := by
    rw [← corr_self, ha.corr_sum (fun j _ ↦ hg j), ← ht]
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro j hj
    rw [corr_comm, (hg j).corr_sum (fun k _ ↦ hg k), Finset.sum_eq_single_of_mem j hj,
      corr_self]
    · exact hM _
    · exact fun k _ h ↦ horth h.symm
  have hca : corr l μ f a = n * c := by
    rw [hf.corr_sum (fun j _ ↦ hg j)]
    simp [hc, ht]
  have hh := (hf.corr_sq ha).trans (mul_le_mul_of_nonneg_left haM hf.nonneg)
  rw [hca] at hh
  rw [max_lt_iff, div_lt_iff₀ (sq_pos_of_ne_zero hc0)] at hn
  nlinarith only [mul_lt_mul_of_pos_left hn.2 hn.1, hh]

end B2

/-! ### Localization -/

section

variable [TopologicalSpace X]

def Tight (l : Ultrafilter ι) (μ : Measure X) (f : ι → X → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ level l (μ.restrict Kᶜ) f ≤ ε

lemma Tight.reindex {κ : Type*} {f : ι → X → E} (h : Tight l μ f)
    (hf : B2 l μ f s) {m : Ultrafilter κ} {j : κ → ι} (hj : Tendsto j m l) :
    Tight m μ (fun n ↦ f (j n)) := by
  intro ε hε
  obtain ⟨K,hK,hK'⟩ := h ε hε
  rw [← (hf.restrict _).level_reindex hj] at hK'
  exact ⟨K,hK,hK'⟩
end

structure Cut (p : X → ℝ) : Prop where
  measurable : Measurable p
  nonneg (x) : 0 ≤ p x
  le (x) : p x ≤ 1

lemma Cut.one : Cut (fun _ : X ↦ 1) :=
  ⟨measurable_const, fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩

lemma Cut.mul {p q : X → ℝ} (hp : Cut p) (hq : Cut q) :
    Cut (fun x ↦ p x * q x) :=
  ⟨hp.measurable.mul hq.measurable,
    fun _ ↦ mul_nonneg (hp.nonneg _) (hq.nonneg _),
    fun _ ↦ (mul_le_of_le_one_left (hq.nonneg _) (hp.le _)).trans (hq.le _)⟩

lemma Cut.compl {p : X → ℝ} (hp : Cut p) : Cut (fun x ↦ 1 - p x) :=
  ⟨measurable_const.sub hp.measurable,
    fun _ ↦ sub_nonneg.mpr (hp.le _),
    fun _ ↦ sub_le_self _ (hp.nonneg _)⟩

lemma Cut.mul_norm_le {p : X → ℝ} (hp : Cut p) (x) (r : ℝ) :
    ‖p x * r‖ ≤ 1 * ‖r‖ := by
  rw [norm_mul, Real.norm_eq_abs (p x), abs_of_nonneg (hp.nonneg _)]
  gcongr; exact hp.le _

lemma B2.cut {f : ι → X → ℝ} (hf : B2 l μ f s) {p : X → ℝ} (hp : Cut p) :
    B2 l μ (fun i x ↦ p x * f i x) s :=
  hf.of_le_mul 1 (fun i ↦ hp.measurable.aestronglyMeasurable.mul (hf.mem i).aestronglyMeasurable)
    (fun _ _ ↦ hp.mul_norm_le ..)

lemma B2.level_cut {f : ι → X → ℝ} (hf : B2 l μ f s) {p : X → ℝ} (hp : Cut p) :
    level l μ (fun i x ↦ p x * f i x) ≤ level l μ f := by
  refine le_of_tendsto_of_tendsto' (hf.cut hp).tendsto hf.tendsto (fun i ↦ ?_)
  exact (energy_le_mul (f := fun x ↦ p x * f i x) (hf.mem i) 1
    (.of_forall fun _ ↦ hp.mul_norm_le ..)).trans (by simp)

lemma corr_restrict_of_zero {s : Set X} {f g : ι → X → ℝ}
    (h : ∀ i x, x ∉ s → g i x = 0) :
    corr l (μ.restrict s) f g = corr l μ f g := by
  unfold corr
  congr 1; ext i
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := fun x ↦ f i x * g i x) (fun x hx ↦ by simp [h i x hx])

/-- Localize tests of vanishing correlation. Near each point, we assume they
vanish after introducing a sufficiently small bump cutoff. We allow a predicate
`P` to specify allowed cutoffs, e.g. smoothness. -/
lemma Tight.corr_eq_of_local [TopologicalSpace X] {f g : ι → X → ℝ}
    (ht : Tight l μ f) (hf : B2 l μ f s) (hg : B2 l μ g s')
    (P : (X → ℝ) → Prop) (h1 : P (fun _ ↦ 1))
    (hl : ∀ x : X, ∃ b : X → ℝ, Cut b ∧ (∀ᶠ y in 𝓝 x, b y = 1) ∧
      ∀ p, Cut p → P p →
        P (fun y ↦ (1 - b y) * p y) ∧
        corr l μ f (fun i y ↦ b y * p y * g i y) = 0) :
    corr l μ f g = 0 := by
  classical
  choose b hb hn hc using hl
  have aux (t : Finset X) : ∃ p, Cut p ∧ P p ∧
      (∀ x ∈ t, ∀ y, b x y = 1 → p y = 0) ∧
      corr l μ f (fun i y ↦ p y * g i y) = corr l μ f g := by
    induction t using Finset.induction with
    | empty => exact ⟨_,.one,h1,by simp, by simp⟩
    | @insert x t _ ih =>
      obtain ⟨p,hp,hP,hz,he⟩ := ih
      obtain ⟨hP',he'⟩ := hc x p hp hP
      refine ⟨_, (hb x).compl.mul hp, hP', ?_, ?_⟩
      · intro z hz' y hy
        rcases Finset.mem_insert.mp hz' with rfl | hz'
        · simp [hy]
        · rw [hz z hz' y hy, mul_zero]
      · simp only [sub_mul, one_mul]
        rw [hf.corr_sub (hg.cut hp) (hg.cut ((hb x).mul hp)), he', he, sub_zero]
  by_contra h
  have pos : 0 < level l μ g + 1 := by linarith [hg.nonneg]
  obtain ⟨ε,hε,hε'⟩ := exists_between (div_pos (sq_pos_of_ne_zero h) pos)
  obtain ⟨K,hK,hK'⟩ := ht ε hε
  obtain ⟨t,_,ht⟩ := hK.elim_nhds_subcover (fun x ↦ {y | b x y = 1}) (fun x _ ↦ hn x)
  obtain ⟨p,hp,_,hz,he⟩ := aux t
  rw [lt_div_iff₀ pos, ← he, ← corr_restrict_of_zero (s := Kᶜ)] at hε'
  · exact hε'.not_ge (((hf.restrict _).corr_sq ((hg.cut hp).restrict _)).trans
      (mul_le_mul hK' ((((hg.cut hp).level_mono_measure Measure.restrict_le_self).trans
        (hg.level_cut hp)).trans (by linarith))
        (((hg.cut hp).restrict _).nonneg) hε.le))
  · intro i y hy
    obtain ⟨x,hxy⟩ := mem_iUnion.mp (ht (not_not.mp hy))
    obtain ⟨hx,he⟩ := mem_iUnion.mp hxy
    rw [hz x hx y he, zero_mul]

lemma Tight.corr_eq_of_small [TopologicalSpace X] [OpensMeasurableSpace X]
    {f g : ι → X → ℝ} (ht : Tight l μ f) (hf : B2 l μ f s) (hg : B2 l μ g s')
    (hl : ∀ x : X, ∃ u ∈ 𝓝 x, B2 l (μ.restrict u) g True) :
    corr l μ f g = 0 := by
  apply ht.corr_eq_of_local hf hg (fun _ ↦ True) trivial
  intro x
  obtain ⟨u,hx,hu⟩ := hl x
  obtain ⟨v,hv,hvo,hvx⟩ := mem_nhds_iff.mp hx
  have hm := hvo.measurableSet
  have hb : Cut (v.indicator (fun _ ↦ 1)) := by
    refine ⟨measurable_const.indicator hm, fun y ↦ ?_, fun y ↦ ?_⟩ <;>
      by_cases hy : y ∈ v <;> simp [hy]
  refine ⟨_, hb, mem_of_superset (hvo.mem_nhds hvx) (fun _ h ↦ indicator_of_mem h _),
    fun p hp _ ↦ ⟨trivial,?_⟩⟩
  rw [← corr_restrict_of_zero (s := u)]
  · exact (hf.restrict _).corr_eq_zero (hu.cut (hb.mul hp))
  · exact fun i y hy ↦ by simp [show y ∉ v from mt (@hv y) hy]

/-! ### Iterated limit with summable estimates -/

noncomputable def outer (l : Ultrafilter ι) : Ultrafilter (ℕ × ι) :=
  (Ultrafilter.of atTop).bind (fun t ↦ l.map (Prod.mk t))

lemma eventually_outer {P : ℕ × ι → Prop}
    (h : ∀ᶠ t in atTop, ∀ᶠ i in l, P (t,i)) : ∀ᶠ p in outer l, P p :=
  show ∀ᶠ t in Ultrafilter.of (atTop (α := ℕ)), ∀ᶠ i in l, P (t,i) from
    h.filter_mono (Ultrafilter.of_le _)

lemma outer_snd : Tendsto (@Prod.snd ℕ ι) (outer l) l :=
  fun _ h ↦ eventually_outer (.of_forall fun _ ↦ h)

lemma tendsto_outer {a : ℕ × ι → ℝ} {b : ℕ → ℝ} {c : ℝ}
    (ha : ∀ t, Tendsto (fun i ↦ a (t,i)) l (𝓝 (b t)))
    (hb : Tendsto b atTop (𝓝 c)) : Tendsto a (outer l) (𝓝 c) := by
  intro s hs
  obtain ⟨u,hus,hu,hc⟩ := mem_nhds_iff.mp hs
  apply eventually_outer
  filter_upwards [hb.eventually (hu.mem_nhds hc)] with t ht
  exact ((ha t).eventually (hu.mem_nhds ht)).mono fun _ h ↦ hus h

lemma B2.outer_small {f : ℕ × ι → X → E}
    (hm : ∀ p, MemLp (f p) 2 μ)
    (h : ∃ C, ∀ N, ∀ᶠ i in l, ∑ t ∈ Finset.range N, energy μ (f (t,i)) ≤ C) :
    B2 (outer l) μ f True := by
  obtain ⟨C,hC⟩ := h
  have hb (t) : B2 l μ (fun i ↦ f (t,i)) := by
    apply B2.of_bound (fun _ ↦ hm _) (C := C)
    filter_upwards [hC (t+1)] with i hi
    exact le_trans (Finset.single_le_sum (f := fun n ↦ energy μ (f (n,i)))
      (fun _ _ ↦ energy_nonneg ..) (Finset.mem_range.mpr (Nat.lt_succ_self t))) hi
  have hs := summable_of_sum_range_le (fun t ↦ (hb t).nonneg)
    (fun N ↦ le_of_tendsto (tendsto_finsetSum _ (fun t _ ↦ (hb t).tendsto)) (hC N))
  exact B2.of_zero hm (tendsto_outer (fun t ↦ (hb t).tendsto) hs.tendsto_atTop_zero)

end OAI.NumberTheory.Transcendence.Arcs.Scene.Gap
