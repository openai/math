module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Testing a nonzero function of many variables

Hypothesis: in one variable, there are test functions sufficient to
detect nonzero partial integrals over other variables. Conclusion:
we can pair the joint function with a product test.

Argument: consider pairings against tests, using a test and measure
for each variable. There is a nonzero pairing for Dirac measures.
By hypothesis, we can keep a nonzero pairing while changing a single
variable's test and measure to ones of the desired form.

For applications to cusp forms on a Levi.
-/

open Function MeasureTheory Filter

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

/-- Continuous bounded. -/
structure Nice {X : Type} [TopologicalSpace X] (f : X → ℂ) : Prop where
  continuous : Continuous f
  bound : ∃ C, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C

namespace Nice

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {f g : X → ℂ}

lemma const (c : ℂ) : Nice (fun _ : X => c) :=
  ⟨continuous_const, ‖c‖, norm_nonneg _, fun _ => le_rfl⟩

lemma mul (hf : Nice f) (hg : Nice g) : Nice (fun x => f x * g x) := by
  obtain ⟨C, hC, hf'⟩ := hf.bound
  obtain ⟨D, hD, hg'⟩ := hg.bound
  exact ⟨hf.continuous.mul hg.continuous, C*D, mul_nonneg hC hD, fun x => by
    rw [norm_mul]; exact mul_le_mul (hf' _) (hg' _) (norm_nonneg _) hC⟩

lemma conj (hf : Nice f) : Nice (fun x => starRingEnd ℂ (f x)) :=
  ⟨hf.continuous.star, by simpa using hf.bound⟩

lemma comp {p : Y → X} (hf : Nice f) (hp : Continuous p) :
    Nice (fun y => f (p y)) := by
  obtain ⟨C, hC, h⟩ := hf.bound
  exact ⟨hf.continuous.comp hp, C, hC, fun y => h _⟩

lemma prod {ι : Type} (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i, Nice (f i)) :
    Nice (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (X := X) 1
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (hf i).mul ih

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

lemma integrable (hf : Nice f) : Integrable f μ := by
  obtain ⟨C, -, h⟩ := hf.bound
  exact Integrable.of_bound hf.continuous.aestronglyMeasurable C (.of_forall h)

lemma integral [FirstCountableTopology Y] {h : Y × X → ℂ}
    (hh : Nice h) : Nice (fun y => ∫ x, h (y,x) ∂μ) := by
  obtain ⟨C, hC, hb⟩ := hh.bound
  refine ⟨continuous_of_dominated ?_ ?_ (integrable_const C) ?_,
    C * μ.real Set.univ, by positivity, ?_⟩
  · exact fun _ => (hh.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact fun _ => .of_forall fun x => hb _
  · exact .of_forall fun x => hh.continuous.comp (continuous_id.prodMk continuous_const)
  · exact fun _ => norm_integral_le_of_norm_le_const (.of_forall fun x => hb _)

end Nice

variable {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, MeasurableSpace (X i)]


private lemma diracs [∀ i, MeasurableSingletonClass (X i)] (x : (∀ i, X i)) :
    Measure.pi (fun i => Measure.dirac (x i)) = Measure.dirac x := by
  classical
  refine Measure.pi_eq fun s _ => ?_
  simp only [Measure.dirac_apply, Set.indicator_apply, Pi.one_apply]
  split
  next h => exact (Finset.prod_eq_one fun i _ => ite_eq_left (h i trivial)).symm
  next h =>
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

variable [DecidableEq ι]

private lemma resample (i : ι) (μ ν : ∀ i, Measure (X i))
    [∀ j, IsFiniteMeasure (μ j)] [∀ j, IsFiniteMeasure (ν j)]
    (h : ∀ j, j ≠ i → μ j = ν j) (hν : ν i Set.univ = 1) :
    MeasurePreserving (fun p : X i × (∀ i, X i) => update p.2 i p.1)
      ((μ i).prod (Measure.pi ν)) (Measure.pi μ) := by
  let f (p : X i × (∀ i, X i)) := update p.2 i p.1
  have hm : Measurable f := measurable_update'.comp measurable_swap
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t := update s i Set.univ
  have he : f ⁻¹' (Set.univ.pi s) = s i ×ˢ Set.univ.pi t := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, f, t]
    constructor
    · intro hp
      refine ⟨by simpa using hp i, fun j => ?_⟩
      by_cases hj : j = i
      · subst j; simp
      · simpa [hj] using hp j
    · rintro ⟨h₁, h₂⟩ j
      by_cases hj : j = i
      · subst j; simpa
      · simpa [hj] using h₂ j
  rw [he, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase _ (fun j => ν j (t j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => μ j (s j)) (Finset.mem_univ i)]
  simp only [t, update_self, hν, one_mul]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => ?_)
  have hne := (Finset.mem_erase.mp hj).1
  rw [update_of_ne hne, h j hne]


omit [Fintype ι] in
private lemma finite_update (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
    (i : ι) (ν : Measure (X i)) [IsFiniteMeasure ν] (j : ι) :
    IsFiniteMeasure (update μ i ν j) := by
  by_cases h : j = i
  · subst j; rw [update_self]; infer_instance
  · rw [update_of_ne h]; infer_instance

variable {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)]
  [∀ i, TopologicalSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
  [∀ i, SecondCountableTopology (X i)]
  {f g : (∀ i, X i) → ℂ}

omit [Fintype ι] [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
  [∀ i, SecondCountableTopology (X i)] [DecidableEq ι] in
private lemma nice_weight {w : ∀ i, X i → ℂ}
    (hw : ∀ i, Nice (w i)) (s : Finset ι) :
    Nice (fun x : ∀ i, X i => ∏ i ∈ s, w i (x i)) :=
  Nice.prod _ fun i => (hw i).comp (continuous_apply i)

private lemma integral_split (i : ι) (ν : ∀ i, Measure (X i))
    [∀ i, IsFiniteMeasure (ν i)] (h : ∀ j, j ≠ i → μ j = ν j) (hν : ν i Set.univ = 1)
    (hf : Nice f) :
    (∫ x, f x ∂Measure.pi μ) =
      ∫ p : X i × (∀ i, X i), f (update p.2 i p.1) ∂((μ i).prod (Measure.pi ν)) := by
  have hm := resample i μ ν h hν
  rw [← hm.map_eq]
  exact integral_map hm.measurable.aemeasurable hf.continuous.aestronglyMeasurable

omit [Fintype ι] [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
  [∀ i, SecondCountableTopology (X i)] in
private lemma nice_split (i : ι) (hf : Nice f) :
    Nice (fun p : X i × (∀ i, X i) => f (update p.2 i p.1)) :=
  hf.comp ((continuous_update i).comp continuous_swap)

/-- Congruence by comparison of one-variable integrals. -/
lemma integral_pi_slice_eq (i : ι) [Nonempty (X i)] (hf : Nice f) (hg : Nice g)
    (he : ∀ x, (∫ t, f (update x i t) ∂μ i) = ∫ t, g (update x i t) ∂μ i) :
    (∫ x, f x ∂Measure.pi μ) = ∫ x, g x ∂Measure.pi μ := by
  let ν := update μ i (Measure.dirac (Classical.ofNonempty))
  have : ∀ j, IsFiniteMeasure (ν j) := finite_update _ _ _
  have h j (hj : j ≠ i) : μ j = ν j := (update_of_ne hj ..).symm
  have hν : ν i Set.univ = 1 := by simp [ν]
  rw [integral_split i ν h hν hf, integral_split i ν h hν hg,
    integral_prod_symm _ (nice_split i hf).integrable,
    integral_prod_symm _ (nice_split i hg).integrable]
  exact integral_congr_ae (.of_forall he)

private lemma integral_weight (i : ι) (ν : ∀ i, Measure (X i))
    [∀ i, IsFiniteMeasure (ν i)] (h : ∀ j, j ≠ i → μ j = ν j) (hν : ν i Set.univ = 1)
    (hf : Nice f) {w : ∀ i, X i → ℂ} (hw : ∀ i, Nice (w i))
    {b : (∀ i, X i) → ℂ}
    (hb : ∀ x, b x = ∏ j ∈ Finset.univ.erase i, w j (x j)) :
    (∫ x, (∏ j, w j (x j)) * f x ∂Measure.pi μ) =
      ∫ t, w i t * (∫ x, b x * f (update x i t) ∂Measure.pi ν) ∂μ i := by
  have hn := (nice_weight hw Finset.univ).mul hf
  rw [integral_split i ν h hν hn, integral_prod _ (nice_split i hn).integrable]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [hb, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1]

/-- Tests detect nonzero partial integrals. -/
def Detects (μ : ∀ i, Measure (X i)) (f : (∀ i, X i) → ℂ)
    (P : ∀ i, (X i → ℂ) → Prop) : Prop :=
  ∀ (i : ι) (η : Measure (∀ i, X i)) [IsFiniteMeasure η] (b : (∀ i, X i) → ℂ), Nice b →
  ∀ h : X i → ℂ, Nice h → (∀ t, h t = ∫ x, b x * f (update x i t) ∂η) →
    h ≠ 0 → ∃ w, P i w ∧ Nice w ∧ (∫ t, w t * h t ∂μ i) ≠ 0

variable [∀ i, MeasurableSingletonClass (X i)]
  {P : ∀ i, (X i → ℂ) → Prop}

private lemma Detects.aux (hd : Detects μ f P) (hf : Nice f)
    {x} (hx : f x ≠ 0) (s : Finset ι) :
    ∃ (ν : ∀ i, Measure (X i)) (w : ∀ i, X i → ℂ),
      (∀ i, IsFiniteMeasure (ν i)) ∧
      (∀ i, Nice (w i)) ∧
      (∀ i ∈ s, ν i = μ i ∧ P i (w i)) ∧
      (∀ i, i ∉ s → ν i Set.univ = 1) ∧
      (∫ y, (∏ j, w j (y j)) * f y ∂Measure.pi ν) ≠ 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun i => Measure.dirac (x i), fun _ _ => 1, fun _ => inferInstance,
      fun _ => .const 1, by simp, by simp, ?_⟩
    rw [diracs]
    simpa using hx
  | @insert i s hi ih =>
    obtain ⟨ν, w, _, hw, hs, hν, hn⟩ := ih
    let b := fun y : ∀ i, X i => ∏ j ∈ Finset.univ.erase i, w j (y j)
    have hb : Nice b := nice_weight hw _
    let k t := ∫ y, b y * f (update y i t) ∂Measure.pi ν
    have hk : Nice k := ((hb.comp continuous_snd).mul (nice_split i hf)).integral
    have hk0 : k ≠ 0 := by
      rw [integral_weight i ν (fun _ _ => rfl) (hν i hi) hf hw (b := b) (fun _ => rfl)] at hn
      change (∫ t, w i t * k t ∂ν i) ≠ 0 at hn
      intro hz
      exact hn (by simp [hz])
    obtain ⟨v, hv, hv', hvk⟩ := hd i (Measure.pi ν) b hb k hk (fun _ => rfl) hk0
    let ν' := update ν i (μ i)
    let w' := update w i v
    have : ∀ j, IsFiniteMeasure (ν' j) := finite_update _ _ _
    have hw' j : Nice (w' j) := by
      by_cases h : j = i
      · subst j; simpa [w']
      · simpa [w', h] using hw j
    refine ⟨ν', w', this, hw', fun j hj => ?_, fun j hj => ?_, ?_⟩
    · by_cases h : j = i
      · subst j; simpa [ν', w']
      · simpa [ν', w', h] using hs j ((Finset.mem_insert.mp hj).resolve_left h)
    · simp only [Finset.mem_insert, not_or] at hj
      simpa [ν', hj.1] using hν j hj.2
    · have hb' y : b y = ∏ j ∈ Finset.univ.erase i, w' j (y j) :=
        Finset.prod_congr rfl fun j hj => by simp [w', (Finset.mem_erase.mp hj).1]
      rw [integral_weight i ν (fun j hj => update_of_ne hj ..) (hν i hi) hf hw' hb']
      simp only [w', ν', update_self]
      exact hvk

lemma Detects.test (hd : Detects μ f P) (hf : Nice f) {x} (hx : f x ≠ 0) :
    ∃ w : ∀ i, X i → ℂ, (∀ i, P i (w i)) ∧ (∫ y, (∏ j, w j (y j)) * f y ∂Measure.pi μ) ≠ 0 := by
  obtain ⟨ν, w, -, -, h, -, hn⟩ := hd.aux hf hx Finset.univ
  exact ⟨w, fun i => (h i (Finset.mem_univ _)).2,
    (show ν = μ from funext fun i => (h i (Finset.mem_univ _)).1) ▸ hn⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
