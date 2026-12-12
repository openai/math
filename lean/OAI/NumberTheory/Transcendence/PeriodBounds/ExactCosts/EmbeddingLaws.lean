module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.ArithmeticData
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Degree
import OAI.NumberTheory.Transcendence.Arith.Adelic.Basic
import OAI.NumberTheory.Transcendence.Arith.Place.Budget
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
## Embedding laws, and sampling with embeddings

Some API over `Roof`. In particular:
* Haar probabilities at each rational place, consistent.
* Integrability for the mean-log charge.
* Conditional support measurability.
* Summability for the tail.

All statements with `sky` work with infinite algebraic extensions unless noted.
See also `EmbeddingLaw.ExistenceOfSamples` (shower), and `Arith`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts

open Tensor Tensor.Flat Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open MeasureTheory ProbabilityTheory Arith EmbeddingLaw TopologicalSpace
attribute [local instance] Arith.primes_fact
open scoped BigOperators ENNReal

variable {K X : Type} [Field K]

section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
  {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
  (v : RPlace)

lemma sky_qbar : sky qbar v = shower _ :=
  (shower_preserving (subq qbar)).map_eq

lemma shower_sky (i : K →+* qbar) :
    MeasurePreserving (fun σ => σ.comp i) (shower (completedAt v)) (sky K v) := by
  have h : MeasurePreserving (fun σ => σ.comp (subq K)) (shower (completedAt v)) (sky K v) :=
    ⟨meas_pull _,rfl⟩
  obtain ⟨j,rfl⟩ := Emb.exists_comp_eq (subq K) i
  exact h.comp (shower_preserving j)

lemma sky_pull (i : K →+* F) :
    MeasurePreserving (fun σ => σ.comp i) (sky F v) (sky K v) := by
  refine ⟨meas_pull i, ?_⟩
  rw [← (shower_sky v (subq F)).map_eq, Measure.map_map (meas_pull _) (meas_pull _)]
  exact (shower_sky v ((subq F).comp i)).map_eq

end

section NumberField
variable [NumberField K] (v : RPlace)

lemma sky_singleton (σ) : sky K v {σ} = (Module.finrank ℚ K : ℝ≥0∞)⁻¹ :=
  (Measure.map_apply (meas_pull _) (measurableSet_singleton _)).trans (shower_fiber _ _)

lemma integral_sky (f : (K →+* completedAt v) → ℝ) :
    ∫ σ, f σ ∂(sky K v) = 𝔼 σ, f σ := by
  rw [integral_fintype Integrable.of_finite, Finset.expect_eq_sum_div_card]
  simp [Measure.real, sky_singleton, NumberField.Embeddings.card, ← Finset.mul_sum, div_eq_inv_mul]

end NumberField

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

open scoped Arith.Often in
lemma sky_push {v u : RPlace} (j : completedAt v →+* completedAt u) :
    MeasurePreserving (fun σ => j.comp σ) (sky K v) (sky K u) := by
  have h : Measurable (fun σ : K →+* _ => j.comp σ) :=
    meas_into fun x s => meas_path x (j ⁻¹' s)
  refine ⟨h, ?_⟩
  let p := showerBase (completedAt v)
  have h₁ := (shower_sky v (subq K)).comp (drops_preserving p)
  have h₂ := (shower_sky u (subq K)).comp (drops_preserving (j.comp p))
  rw [← h₁.map_eq, Measure.map_map h h₁.measurable]
  exact h₂.map_eq

lemma sky_mirror : MeasurePreserving mirror (sky K none) (sky K none) :=
  sky_push (v:=none) (u:=none) (starRingEnd ℂ)

section Events

variable {v : RPlace} {t : ℝ} [Finite X]
  {I : Type*} [MeasurableSpace I] {μ : Measure I} [IsFiniteMeasure μ]
  {σ : I → (K →+* completedAt v)}
  {P : I → Warm v t}

lemma measurable_draw {E : Type*} [MeasurableSpace E] (x : X → K)
    {g : (X → completedAt v) → Warm v t → E} (hg : ∀ y, Measurable (g y))
    (h : Measurable σ) (hp : Measurable P) :
    Measurable (fun i => g (σ i ∘ x) (P i)) := by
  have := numberField_jointField (Set.finite_range x)
  have m : Measurable (fun z : (_ →+* _) × _ => g (z.1 ∘ jointRep x) z.2) :=
    measurable_from_prod_countable_right (fun τ => hg (τ ∘ jointRep x))
  exact m.comp (((meas_pull (jointField x).val.toRingHom).comp h).prodMk hp)

lemma bound_draw (x : X → K)
    {g : (X → completedAt v) → Warm v t → ℝ} (hg : ∀ y, Continuous (g y)) :
    ∃ C, ∀ (τ : K →+* completedAt v) Q, ‖g (τ ∘ x) Q‖ ≤ C := by
  have := numberField_jointField (Set.finite_range x)
  choose c hc using fun σ : _ →+* _ =>
    isCompact_univ.exists_bound_of_continuousOn (hg (σ ∘ jointRep x)).continuousOn
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, fun τ Q => (hc (τ.comp (jointField x).val.toRingHom) Q trivial).trans
    (hC (Set.mem_range_self _))⟩

lemma integrable_draw (x : X → K)
    {g : (X → completedAt v) → Warm v t → ℝ} (hg : ∀ y, Continuous (g y))
    (h : Measurable σ) (hp : Measurable P) :
    Integrable (fun i => g (σ i ∘ x) (P i)) μ := by
  obtain ⟨C,hC⟩ := bound_draw x hg
  exact .of_bound (measurable_draw x (fun y => (hg y).measurable) h hp).aestronglyMeasurable C
    (Eventually.of_forall fun _ => hC ..)

lemma integrable_log [Nonempty X] (L : Layout Plane X) (x : X → K)
    (h : Measurable σ) (hp : Measurable P) :
    Integrable (fun i => (P i).log L (σ i ∘ x)) μ :=
  integrable_draw x (Warm.continuous_log L) h hp

lemma measurable_event {E : Type*} [MeasurableSpace E] (x : X → K) (g : (X → completedAt v) → E)
    (h : Measurable σ) : Measurable (fun i => g (σ i ∘ x)) := by
  have := numberField_jointField (Set.finite_range x)
  have m : Measurable (fun σ : _ →+* _ => g (σ ∘ jointRep x)) := measurable_of_finite _
  exact m.comp ((meas_pull (jointField x).val.toRingHom).comp h)

lemma finite_draw (x : X → K) :
    (Set.range fun σ : K →+* completedAt v => σ ∘ x).Finite := by
  have := numberField_jointField (Set.finite_range x)
  exact (Set.finite_range fun σ : _ →+* completedAt v => σ ∘ jointRep x).subset <| by
    rintro _ ⟨σ,rfl⟩
    exact ⟨σ.comp (jointField x).val.toRingHom, rfl⟩

lemma integrable_event (x : X → K) (g : (X → completedAt v) → ℝ) (h : Measurable σ) :
    Integrable (fun i => g (σ i ∘ x)) μ := by
  obtain ⟨C,hC⟩ := ((finite_draw x).image (fun y => ‖g y‖)).bddAbove
  exact .of_bound (measurable_event x g h).aestronglyMeasurable C
    (Eventually.of_forall fun i => hC ⟨_, Set.mem_range_self (σ i), rfl⟩)

end Events

section Support

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [TopologicalSpace β] [OpensMeasurableSpace β] [SecondCountableTopology β]

lemma measurableSet_kernel_support (κ : Kernel α β) :
    MeasurableSet {z : α × β | z.2 ∈ (κ z.1).support} := by
  simp only [(isBasis_countableBasis β).nhds_hasBasis.mem_measureSupport,
    and_imp, Set.ofPred_forall]
  refine .biInter (countable_countableBasis β) (fun s hs => ?_)
  have m := ((isBasis_countableBasis β).isOpen hs).measurableSet
  simp only [imp_iff_not_or, Set.ofPred_or]
  exact (measurable_snd m).compl.union <|
    measurableSet_lt measurable_const ((κ.measurable_coe m).comp measurable_fst)

lemma ae_kernel_support (μ : Measure α) [SFinite μ]
    (κ : Kernel α β) [IsSFiniteKernel κ] :
    ∀ᵐ z ∂μ ⊗ₘ κ, z.2 ∈ (κ z.1).support :=
  (Measure.ae_compProd_iff (measurableSet_kernel_support _)).mpr
    (Eventually.of_forall fun _ => Measure.support_mem_ae)

end Support

namespace Sheet

variable {B : ConicProfile K} {s : Set RPlace} {t : ℝ} (D : Sheet B s t)
  (v : RPlace) (hv : v ∈ s)

lemma ae_support : ∀ᵐ z ∂D.joint v hv, z.2 ∈ (D.law v hv z.1).support :=
  ae_kernel_support ..

lemma ae_perks : ∀ᵐ z ∂D.joint v hv, PriceBounds B v z.1 z.2 :=
  (D.ae_support v hv).mono fun _ hz => (D.kind v hv _).perks _ hz

lemma mean_iterated [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → K) :
    D.mean v hv L x = ∫ σ, ∫ P, Warm.log P L (σ ∘ x) ∂(D.law v hv σ) ∂(sky K v) :=
  Measure.integral_compProd (integrable_log _ _ measurable_fst measurable_snd)

lemma joint_fst : MeasurePreserving Prod.fst (D.joint v hv) (sky K v) :=
  ⟨measurable_fst, Measure.fst_compProd _ _⟩

end Sheet

variable [Fintype X]

lemma size_norm {v : RPlace} (hv : v ≠ none) (x : X → completedAt v) :
    size v x = ‖x‖ := by
  obtain _|p := v
  · contradiction
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_eq_norm (F := ℂ_[p.val]) x

lemma size_nonneg (v : RPlace) (x : X → completedAt v) :
    0 ≤ size v x := by
  by_cases h : v = none
  · subst v; exact eu_nonneg x
  · rw [size_norm h]; exact norm_nonneg _

lemma size_pos (v : RPlace) {x : X → completedAt v} (hx : x ≠ 0) :
    0 < size v x := by
  by_cases h : v = none
  · subst v; exact eu_pos hx
  · rw [size_norm h]; exact norm_pos_iff.mpr hx

lemma size_zero (v : RPlace) : size (X := X) v 0 = 0 := by
  by_cases h : v = none
  · subst v; exact eu_zero
  · rw [size_norm h, norm_zero]

lemma tailFee_push {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (i : K →+* F)
    (v : RPlace) (x : X → K) :
    tailFee v (i ∘ x) = tailFee v x := by
  unfold tailFee
  rw [← (sky_pull v i).map_eq, integral_map (meas_pull _).aemeasurable
    (measurable_event x (fun y => Real.log (size v y)) measurable_id').aestronglyMeasurable]
  rfl

/-- Adapted from `OAI.NumberTheory.Transcendence.Exponential.Heights.Tail.logs` (Qbar). -/
lemma eventually_size [Nonempty X] {x : X → K} (hx : x ≠ 0) :
    ∀ᶠ v : RPlace in cofinite, ∀ σ : K →+* completedAt v, size v (σ ∘ x) = 1 := by
  have := numberField_jointField (Set.finite_range x)
  let y := jointRep x
  have hy : y ≠ 0 := fun h => hx (funext fun i => congrArg Subtype.val (congrFun h i))
  have := Place.eventually_abvMax (Set.finite_range y) hy
  have fin := (eventually_cofinite.mp this).image Place.base
  filter_upwards [fin.eventually_cofinite_notMem, eventually_cofinite_ne none] with v hf hv σ
  let e := Emb.ofCompleted v (σ.comp (jointField x).val.toRingHom)
  have hi (i) : e.place.abv (y i) = ‖(σ ∘ x) i‖ := by
    rw [Emb.place_abv, ← Emb.norm_cHom, Emb.cHom_ofCompleted]
    rfl
  have hm : e.place.abvMax y = 1 := by
    by_contra h
    exact hf ⟨_,h,e.base_place⟩
  rw [size_norm hv, ← hm]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by rw [hm]; norm_num)]
    intro i
    have := e.place.le_abvMax (Set.finite_range y) i
    rw [hi] at this
    exact this
  · obtain ⟨i,he⟩ := e.place.exists_eq_abvMax (Set.finite_range y)
    rw [← he, hi]
    exact norm_le_pi_norm (σ ∘ x) i

lemma tailFee_finite (x : X → K) : (Function.support fun v => tailFee v x).Finite := by
  change ∀ᶠ v in cofinite, tailFee v x = 0
  by_cases hx : x = 0
  · simp [tailFee, hx, size_zero]
  have : Nonempty X := by
    by_contra! h
    exact hx (Subsingleton.elim _ _)
  filter_upwards [eventually_size hx] with v hv
  simp [tailFee, hv]

lemma summable_tailFee (x : X → K) : Summable (fun v => tailFee v x) :=
  summable_of_hasFiniteSupport (tailFee_finite x)

lemma summable_tailFee_off (x : X → K) (S : Finset RPlace) :
    Summable (fun v => if v ∈ S then 0 else tailFee v x) := by
  refine ((summable_tailFee x).indicator (S : Set RPlace)ᶜ).congr (fun v => ?_)
  simp [Set.indicator]

variable [Nonempty X]
  {B : ConicProfile K} {t : ℝ}

omit [Fintype X] [Nonempty X] in
lemma Spread.refl (L : Layout Plane X) {g : ℝ} (hg : 0 ≤ g) : Spread L L g 1 := by
  obtain ⟨u,hu⟩ := exists_norm_eq Plane hg
  let b : Band L 1 :=
    { I := Empty
      src := Empty.elim
      A := fun _ => Unit
      card := by simp
      msg := fun _ _ => ()
      reads := by rintro ⟨⟩ }
  exact ⟨u,b,b,hu,fun _ _ _ h _ _ => h⟩

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] in
lemma PriceBounds.log_upper {v σ} {P : Warm v t}
    (h : PriceBounds B v σ P) (L : Layout Plane X) (x : X → K) :
    P.log L (σ ∘ x) ≤ B.log L x + t * Real.log (size v (σ ∘ x)) := by
  change Real.log (P.ρ ..) ≤ Real.log (B.ρ ..) + _
  by_cases hx : x = 0
  · simp [hx, Warm.zero, ConicProfile.zero, size_zero]
  have hn : σ ∘ x ≠ 0 := fun e => hx (funext fun i =>
    σ.injective (by simpa using congrFun e i))
  have h₁ := Real.log_le_log (P.pos L hn) (h.upper L x)
  simpa [Real.log_mul (B.pos L hx).ne' (Real.rpow_pos_of_pos (size_pos v hn) t).ne',
    Real.log_rpow (size_pos v hn)] using h₁

variable {s : Set RPlace}

lemma Sheet.mean_upper (D : Sheet B s t) (v : RPlace) (hv : v ∈ s)
    (L : Layout Plane X) (x : X → K) :
    D.mean v hv L x ≤ B.log L x + t * tailFee v x := by
  rw [tailFee, ← (D.joint_fst v hv).map_eq, integral_map measurable_fst.aemeasurable
    (measurable_event x (fun y => Real.log (size v y)) measurable_id').aestronglyMeasurable]
  have I := (integrable_event (μ := D.joint v hv) x
    (fun y => Real.log (size v y)) measurable_fst).const_mul t
  have I' := integrable_const (μ := D.joint v hv) (B.log L x)
  have h := integral_mono_ae (integrable_log L x measurable_fst measurable_snd) (I'.add I)
    ((D.ae_perks v hv).mono fun _ p => p.log_upper L x)
  rw [integral_add' I' I] at h
  simpa [Sheet.mean, integral_const_mul] using h

lemma Sheet.Bridge.partial_sum {D : Sheet B s t} (h : D.Bridge)
    (L : Layout Plane X) {x : X → K} (hx : x ≠ 0)
    (S : Finset RPlace) (hS : ↑S ⊆ s) (ha : none ∈ S) :
    0 ≤ (∑ v ∈ S.attach, (D.mean v (hS v.2) L x - B.log L x))
      + t * ∑' v, if v ∈ S then 0 else tailFee v x := by
  simpa [ConicProfile.margin] using h L L x hx 1 1 zero_lt_one zero_lt_one
    (.refl L zero_le_one) S hS ha _ (summable_tailFee_off x S) (fun _ => le_rfl)

end OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts
