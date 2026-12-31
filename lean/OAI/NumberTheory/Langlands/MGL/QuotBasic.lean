module

public import OAI.NumberTheory.Langlands.BasicTop
public import OAI.NumberTheory.Langlands.MGL.BasicLemmas
public import OAI.NumberTheory.Langlands.AutVolume
public import OAI.NumberTheory.Langlands.HaarQuotient
public import OAI.NumberTheory.Langlands.MGL.Unimodular
public import OAI.NumberTheory.Langlands.IsQHaar.LocalBound
import OAI.NumberTheory.Langlands.AdelicRational

/-!
# The automorphic quotient and its measure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.MGL

open MeasureTheory.Langlands

open _root_.MeasureTheory Filter Topology
open MGL

open MeasureTheory.Measure
open scoped NNReal ENNReal

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)
local notation "D" => MGL n F
local notation "T" => Multiplicative ℝ

/-- For proofs: temporarily install the discrete structures on the rational group. -/
lemma withRatDiscrete (n : ℕ) (F : Type) [Field F] [NumberField F] {P : Prop}
    (h : ∀ [TopologicalSpace (MGL n F)] [DiscreteTopology (MGL n F)]
      [MeasurableSpace (MGL n F)] [DiscreteMeasurableSpace (MGL n F)]
      [Countable (MGL n F)], P) : P := by
  let : TopologicalSpace (MGL n F) := ⊥
  let : DiscreteTopology (MGL n F) := ⟨rfl⟩
  let : MeasurableSpace (MGL n F) := ⊤
  let : MeasurableSingletonClass (MGL n F) := ⟨fun _ => trivial⟩
  exact h

lemma autoMeasure_eq [m : MeasurableSpace D] [DiscreteMeasurableSpace D] :
    autoMeasure n F = qHaar (ratSplit n F) (count.prod volume) (adelHaar n F) := by
  have e : m = ⊤ := top_unique (fun _ _ => .of_discrete)
  rw [e]
  rfl

variable [NeZero n]

lemma ratSplit_closedEmbedding [TopologicalSpace D] [DiscreteTopology D] : IsClosedEmbedding (ratSplit n F) := by
  let f (g : G) := (centered g, logDet g)
  have hf : IsEmbedding f := by
    have he : (fun p : G × T => split n F p.2 * p.1) ∘ f = id := funext split_mul_centered
    exact IsEmbedding.of_comp (continuous_centered.prodMk continuous_logDet)
      ((continuous_split.comp continuous_snd).mul continuous_fst)
      (he.symm ▸ IsEmbedding.id)
  refine IsClosedEmbedding.of_comp hf ?_
  have he : f ∘ ratSplit n F = Prod.map rat id := by
    funext p
    simp [f, ratSplit_apply]
    rfl
  exact he.symm ▸ (discreteEmbedding_rat n F).isClosedEmbedding.prodMap IsClosedEmbedding.id

instance closed_ratSplit : IsClosed ((ratSplit n F).range : Set G) := by
  apply withRatDiscrete n F; intro _ _ _ _ _
  exact ratSplit_closedEmbedding.isClosed_range

instance : T2Space (AutoSpace n F) := by unfold AutoSpace; infer_instance

instance : BorelSpace (AutoSpace n F) := borelSpace_quot _

lemma isQHaar_auto [MeasurableSpace D] [DiscreteMeasurableSpace D] :
    IsQHaar (ratSplit n F) (count.prod volume) (adelHaar n F) (autoMeasure n F) := by
  let : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  rw [autoMeasure_eq]
  exact isQHaar_qHaar ratSplit_closedEmbedding _ _

lemma ae_autoMeasure : ae (autoMeasure n F) = ae (adelHaar n F) := by
  apply withRatDiscrete n F; intro _ _ _ _ _
  rw [autoMeasure_eq]
  exact ae_qHaar ratSplit_closedEmbedding _ _

instance : IsOpenPosMeasure (autoMeasure n F) := by
  apply withRatDiscrete n F; intro _ _ _ _ _
  rw [autoMeasure_eq]
  exact qHaar_openPos ratSplit_closedEmbedding _ _

instance : IsOpenPosMeasure (spaceMeasure n F) := by
  apply withRatDiscrete n F; intro _ _ _ _ _
  exact isQHaar_auto.quot_openPos ratSplit_closedEmbedding

instance : IsLocallyFiniteMeasure (spaceMeasure n F) := by
  apply withRatDiscrete n F; intro _ _ _ _ _
  exact isQHaar_auto.quot_locallyFinite ratSplit_closedEmbedding

instance : SMulInvariantMeasure G (AutoSpace n F) (spaceMeasure n F) := by
  apply withRatDiscrete n F; intro _ _ _ _ _
  exact ⟨fun g _ hs =>
    (isQHaar_auto.quot_preserving ratSplit_closedEmbedding g).measure_preimage hs.nullMeasurableSet⟩

omit [NeZero n] in
lemma spaceMeasure_univ :
    spaceMeasure n F Set.univ = autoMeasure n F Set.univ :=
  map_apply measurable_toAuto MeasurableSet.univ

lemma autoMeasure_right {E : Type*} [TopologicalSpace E] [MulAction ℝ≥0 E]
    {f : G → E} (hf : StronglyMeasurable f)
    (hr : ∀ (γ : D) g, f (rat γ * g) = f g)
    (hs : ∀ t g, f (split n F t * g) = f g) (y : G) :
    IntegralEquiv (autoMeasure n F) (fun g => f (g * y)) (autoMeasure n F) f := by
  apply withRatDiscrete n F; intro _ _ _ _ _
  exact isQHaar_auto.right_unimodular ratSplit_closedEmbedding hf
    (qEquivariant_iff.mpr (fun p g => by rw [ratSplit_apply, mul_assoc, hr, hs])) y

lemma autoMeasure_compact_bound (μ : Measure G) [μ.IsHaarMeasure]
    {s : Set G} (hs : IsCompact s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f : G → ℝ≥0∞), Measurable f →
      (∀ (γ : D) g, f (rat γ * g) = f g) →
      (∀ t g, f (split n F t * g) = f g) →
      ∫⁻ g in s, f g ∂μ ≤ C * ∫⁻ g, f g ∂autoMeasure n F := by
  apply withRatDiscrete n F; intro _ _ _ _ _
  have := Unimodular.right ((count : Measure D).prod (volume : Measure T))
  obtain ⟨C, hC, hc⟩ := isQHaar_auto.compact_bound ratSplit_closedEmbedding hs
  let d : ℝ≥0 := haarScalarFactor μ (adelHaar n F)
  refine ⟨d * C, ENNReal.mul_ne_top ENNReal.coe_ne_top hC, fun f hf hr hs => ?_⟩
  rw [isMulLeftInvariant_eq_smul μ (adelHaar n F), restrict_smul, lintegral_smul_measure, mul_assoc]
  exact mul_le_mul_right (hc f hf fun p g => by rw [ratSplit_apply, mul_assoc, hr, hs]) _

/-! ### Disintegration for rational quotient -/

lemma isDQHaar_split_shift {z : G → T} (hz : Measurable z) :
    IsDQHaar rat (adelHaar n F)
      (((autoMeasure n F).prod volume).map fun p => split n F (p.2 * z p.1) * p.1) := by
  apply withRatDiscrete n F; intro _ _ _ _ _
  refine IsQHaar.isDQHaar ⟨?_⟩
  intro f hf
  let Fsum (g : G) := ∫⁻ γ : D, f (rat γ * g) ∂count
  have hr : Measurable (rat : D →* G) := measurable_of_countable _
  have hs : Measurable (split n F) := continuous_split.measurable
  have hF : Measurable Fsum := Measurable.lintegral_prod_right'
    (f := fun p => f (rat p.2 * p.1)) (hf.comp ((hr.comp measurable_snd).mul measurable_fst))
  have hm : Measurable (fun p : G × T => split n F (p.2 * z p.1) * p.1) :=
    (hs.comp (measurable_snd.mul (hz.comp measurable_fst))).mul measurable_fst
  rw [isQHaar_auto.lintegral hf]
  refine Eq.trans ?_ ((lintegral_map hF hm).trans
    (lintegral_prod _ (hF.comp hm).aemeasurable)).symm
  refine lintegral_congr fun g => ?_
  dsimp only
  rw [lintegral_prod_symm, ← lintegral_mul_right_eq_self _ (z g)]
  · simp only [ratSplit_apply, mul_assoc]
    rfl
  · exact (hf.comp (ratSplit_closedEmbedding.continuous.measurable.mul_const g)).aemeasurable

lemma isDQHaar_split :
    IsDQHaar rat (adelHaar n F)
      (((autoMeasure n F).prod volume).map fun p => split n F p.2 * p.1) := by
  simpa only [mul_one] using isDQHaar_split_shift (z := fun _ : G => 1) measurable_const

lemma isDQHaar_split_centered :
    IsDQHaar rat (adelHaar n F)
      (((autoMeasure n F).prod volume).map fun p => split n F p.2 * centered p.1) := by
  simpa only [map_mul, mul_assoc, centered_apply] using isDQHaar_split_shift
    (z := fun g : G => (logDet g)⁻¹) continuous_logDet.measurable.inv

lemma isDQHaar_centered_swap :
    IsDQHaar rat (adelHaar n F)
      (((volume : Measure T).prod (autoMeasure n F)).map
        fun p => split n F p.1 * centered p.2) := by
  rw [← prod_swap, map_map _ measurable_swap]
  · exact isDQHaar_split_centered
  · exact (continuous_split.measurable.comp measurable_fst).mul
      (continuous_centered.measurable.comp measurable_snd)

lemma auto_dQHaar {E : Type*} [TopologicalSpace E] [MulAction ℝ≥0 E]
    {f : G → E} (hf : StronglyMeasurable f)
    (hr : ∀ (γ : D) g, f (rat γ * g) = f g) :
    IntegralEquiv (dQHaar rat (adelHaar n F)) f ((autoMeasure n F).prod volume)
      (fun p => f (split n F p.2 * p.1)) :=
  (isDQHaar_dQHaar (discreteEmbedding_rat n F) _).subst isDQHaar_split (discreteEmbedding_rat n F)
    ((continuous_split.measurable.comp measurable_snd).mul measurable_fst) hf hr


/-! ### The contragredient automorphism -/

lemma preserving_of_involutive {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {f : H → H} (hf : Continuous f) (hm : ∀ x y, f (x*y) = f x * f y)
    (hi : Function.Involutive f) (μ : Measure H) [μ.IsHaarMeasure] :
    MeasurePreserving f μ μ := by
  let e : H ≃ₜ* H :=
    { toFun := f
      invFun := f
      left_inv := hi
      right_inv := hi
      map_mul' := hm
      continuous_toFun := hf
      continuous_invFun := hf }
  have : IsHaarMeasure (μ.map f) := e.isHaarMeasure_map μ
  refine ⟨hf.measurable, ?_⟩
  have he : (μ.map f).map f = μ := by rw [map_map hf.measurable hf.measurable, hi.comp_self, Measure.map_id]
  have hmono {a b : ℝ≥0} (h : a ≤ b) : a • μ ≤ b • μ :=
    fun _ => mul_le_mul_left (ENNReal.coe_le_coe.mpr h) _
  have hs := isMulLeftInvariant_eq_smul (μ.map f) μ
  rcases le_total (haarScalarFactor (μ.map f) μ) 1 with h | h
  · have hle : μ.map f ≤ μ := hs.trans_le ((hmono h).trans_eq
      (one_smul _ _))
    exact le_antisymm hle (he.symm.trans_le (Measure.map_mono hle hf.measurable))
  · have hle : μ ≤ μ.map f :=
      (one_smul _ _).symm.trans_le ((hmono h).trans_eq hs.symm)
    exact le_antisymm ((Measure.map_mono hle hf.measurable).trans_eq he) hle

omit [NeZero n] in
lemma contragredient_rat (γ : D) :
    contragredient (rat γ) = rat (contragredient γ) := rfl

omit [NeZero n] in
lemma contragredient_split (t : T) :
    contragredient (split n F t) = split n F (t⁻¹) := by
  rw [map_inv]
  exact contragredient_scalar _

omit [NeZero n] in
lemma preserving_contragredient (μ : Measure G) [μ.IsHaarMeasure] :
    MeasurePreserving contragredient μ μ :=
  preserving_of_involutive continuous_contragredient (map_mul _) (fun _ => rfl) _

lemma autoMeasure_contragredient {E : Type*} [TopologicalSpace E] [MulAction ℝ≥0 E]
    {f : G → E} (hf : StronglyMeasurable f)
    (hr : ∀ (γ : D) g, f (rat γ * g) = f g)
    (hs : ∀ t g, f (split n F t * g) = f g) :
    IntegralEquiv (autoMeasure n F) (fun g => f (contragredient g)) (autoMeasure n F) f := by
  apply withRatDiscrete n F; intro _ _ _ _ _
  let c (p : D × T) := (contragredient p.1, p.2⁻¹)
  have hc : Continuous c :=
    (continuous_of_discreteTopology (f := (contragredient : D → D))).comp continuous_fst
    |>.prodMk continuous_snd.inv
  have hm : MeasurePreserving c (count.prod volume) (count.prod volume) :=
    preserving_of_involutive hc (fun _ _ => Prod.ext (map_mul _ _ _) (mul_inv ..))
      (fun _ => Prod.ext rfl (inv_inv _)) _
  refine (isQHaar_auto.subst ?_ ratSplit_closedEmbedding
    continuous_contragredient.measurable hf
    (qEquivariant_iff.mpr (fun p g => by rw [ratSplit_apply, mul_assoc, hr, hs]))).symm
  exact isQHaar_auto.map_preserving ratSplit_closedEmbedding.continuous.measurable
    (preserving_contragredient _) hm (fun _ _ => by
      rw [map_mul, ratSplit_apply, map_mul, contragredient_rat, contragredient_split]; rfl)

end OAI.NumberTheory.Langlands.MGL
