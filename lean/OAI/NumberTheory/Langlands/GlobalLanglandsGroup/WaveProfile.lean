module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.WaveBound
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source.Profile
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpectrumTransfer
import OAI.NumberTheory.Langlands.HilbRep.ASmoothBasic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Wave profiles

Given an evaluation in each play, associate a profile to any wave in
a play. The spectral vectors are integrals of the interpreted field,
hence the energy comparison between two profiles is transferable.
-/

open Filter MeasureTheory Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Source MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
  [Levels F n] [HaveAutoGrowth] [IsFiniteMeasure (autoMeasure n F)]
  {P : Source (MGL n (Adele F))} {a : ℝ → MGL n (Adele F) → ℂ}

local notation "G" => MGL n (Adele F)
local notation "μ" => autoMeasure n F

-- Integral functions below have second-countable domain.
attribute [local instance 110] secondCountableTopologyEither_of_left

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → MGL n (Adele F) → E}

omit [NeZero n] [Levels F n] [HaveAutoGrowth] in
private lemma good_int (hc : Continuous (Function.uncurry f))
    (hb : ∀ T, IsCompact T → ∃ C, ∀ t ∈ T, ∀ g, ‖f t g‖ ≤ C) :
    (∀ t, Integrable (f t) μ) ∧ Continuous (fun t => ∫ g, f t g ∂μ) := by
  have hm (t : ℝ) : AEStronglyMeasurable (f t) μ :=
    (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  constructor
  · intro t
    obtain ⟨C, h⟩ := hb {t} isCompact_singleton
    exact Integrable.of_bound (hm t) C (.of_forall (h t rfl))
  · refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨T, hT, ht⟩ := exists_compact_mem_nhds t
    obtain ⟨C, h⟩ := hb T hT
    refine continuousAt_of_dominated (.of_forall hm) ?_ (integrable_const C)
      (.of_forall fun g => (hc.comp (continuous_id.prodMk continuous_const)).continuousAt)
    filter_upwards [ht] with x hx
    exact .of_forall (h x hx)

end

namespace IsWave

variable (ha : IsWave a) (hs : P.π.Split) (r : AutoRealization P.π)
include ha hs

lemma good (v : P.π.ASmooth) :
    (∀ t, Integrable (fun g => a t g * r.form v g) μ) ∧ Continuous (scalarWave a (r.form v)) := by
  refine good_int (ha.continuous.mul ((form_continuous r v).comp continuous_snd)) fun T hT => ?_
  obtain ⟨m, hm, hv⟩ := Levels.exists_level P.π v
  obtain ⟨d, C, hC, hr⟩ := r.bound
  obtain ⟨K, -, h⟩ := ha.product_bound hT hm d hC.le
  exact ⟨_, h P hs _ hr v hv⟩

def coeff (ha : IsWave a) (hs : P.π.Split) (r : AutoRealization P.π) (t : ℝ) :
    P.π.ASmooth →ₗ[ℂ] ℂ where
  toFun v := scalarWave a (r.form v) t
  map_add' v w := by
    simp only [scalarWave, map_add, Pi.add_apply, mul_add]
    exact integral_add ((ha.good hs r v).1 t) ((ha.good hs r w).1 t)
  map_smul' c v := by
    simp only [scalarWave, map_smul, Pi.smul_apply, mul_smul_comm, integral_smul, RingHom.id_apply]

lemma continuous_coeff (t : ℝ) {m : ℕ} (hm : 0 < m) :
    Continuous (fun v : P.π.aLevel m => ha.coeff hs r t v) := by
  refine continuous_of_continuousAt_zero (f := (ha.coeff hs r t).comp (P.π.aLevel m).subtype) ?_
  rw [ContinuousAt, map_zero]
  obtain ⟨d, C, hC, hr⟩ := r.bound
  obtain ⟨K, -, h⟩ := ha.product_bound (isCompact_singleton (x := t)) hm d hC.le
  refine squeeze_zero_norm (a := fun v : P.π.aLevel m =>
    (K * P.π.aSemi d v) * (μ).real Set.univ) (fun v => ?_) ?_
  · exact norm_integral_le_of_norm_le_const (.of_forall (h P hs _ hr _ v.prop t rfl))
  · have hc : Continuous fun v : P.π.aLevel m =>
        (K * P.π.aSemi d v) * (μ).real Set.univ :=
      (continuous_const.mul ((P.π.continuous_aSemi d).comp
        continuous_subtype_val)).mul continuous_const
    simpa using hc.tendsto 0

omit ha hs [HaveAutoGrowth] in
private lemma aux {E : Type} [TopologicalSpace E] (f : E → ℂ) {s : Set E}
    (hc : Continuous (fun y : s => f y))
    {x : E} (hx : x ∈ s) {u : ℕ → E} (hu : ∀ i, u i ∈ s)
    (h : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun i => f (u i)) atTop (𝓝 (f x)) := by
  have hh : Tendsto (fun i => (⟨_, hu i⟩ : s)) atTop (𝓝 ⟨_, hx⟩) := tendsto_subtype_rng.mpr h
  exact (hc.tendsto _).comp hh

private lemma tendsto_coeff (t : ℝ) (S : AutoApprox n F) (v : P.π.ASmooth) :
    Tendsto (fun i => ha.coeff hs r t (S.op P.π i (P.π.aVal v)))
      atTop (𝓝 (ha.coeff hs r t v)) := by
  obtain ⟨m, hm, hv⟩ := Levels.exists_level P.π v
  exact aux (ha.coeff hs r t) (s := P.π.aLevel m) (ha.continuous_coeff hs r t hm)
    hv (fun i => S.preserves P.π i hv) (S.tendsto_smooth _ v)

end IsWave

namespace Source.Evaluator

variable {S : AutoApprox n F} {r : AutoRealization P.π}
  {ι : Type} {A : Arena P ι} {Q : Source (MGL n (Adele F))}
  (e : Evaluator r S A) (hs : P.π.Split) (R : A.Play Q)

def z (a : ℝ → G → ℂ) (i : ℕ) (t : ℝ) : Q.π :=
  ∫ g, R.vec (e.field a i t g) ∂μ

lemma profile (ha : IsWave a) :
    Profile Q.π.aVal (ha.coeff (R.split hs) (e.eval R)) (e.z R a) := by
  have hz (i : ℕ) :
      (∀ t, Integrable (fun g => R.vec (e.field a i t g)) μ) ∧ Continuous (e.z R a i) := by
    have hg := e.good hs ha i
    refine good_int (hg.cont R) fun T hT => ?_
    obtain ⟨C, h⟩ := hg.bound T hT
    exact ⟨C, h R⟩
  let L := ha.coeff (R.split hs) (e.eval R)
  have he (i t x) : ⟪e.z R a i t, x⟫_ℂ = L t (S.op Q.π i x) := by
    have h := (innerSL ℂ x).integral_comp_comm ((hz i).1 t)
    change (∫ g, ⟪x, R.vec (e.field a i t g)⟫_ℂ ∂μ) = ⟪x, e.z R a i t⟫_ℂ at h
    rw [← inner_conj_symm, ← h, ← integral_conj]
    simp only [inner_conj_symm]
    simp only [e.inner_field]
    rfl
  refine ⟨Q.π.aVal_injective, fun i => (hz i).2, ?_, prob S, ?_, ?_, ?_⟩
  · intro t v
    simp only [he]
    exact ha.tendsto_coeff (R.split hs) (e.eval R) t S v
  · exact fun i => ⟨_, S.compact i, S.ae_mem i⟩
  · simp only [mean_cut]
    exact S.tendsto Q.π
  · exact fun i x => ⟨_, by rw [mean_cut]; rfl, fun t => (he i t x).symm⟩

variable {a' : ℝ → MGL n (Adele F) → ℂ}

include hs in
lemma tested (ha : IsWave a) (ha' : IsWave a')
    (ht : Sampling (fun φ =>
      (∫⁻ t, ‖scalarWave a φ t‖ₑ ^ 2) ≤ ∫⁻ t, ‖scalarWave a' φ t‖ₑ ^ 2))
    (hir : Q.π.Irred) (j : ℕ) :
    R.energy μ (e.field a j) ≤ ⨆ i, R.energy μ (e.field a' i) := by
  by_cases hr : (e.eval R).eval = 0
  · refine le_trans ((e.profile hs R ha).le_zero ?_ j) zero_le
    intro t v
    change scalarWave a ((e.eval R).form v) t = 0
    simp [scalarWave, AutoRealization.form_apply, hr]
  obtain ⟨κ, _, b, v, hv, h⟩ := ht Q.π Q.unitary hir (R.split hs) (e.eval R) hr
  have : IsUniformAddGroup Q.π.ASmooth := Q.π.aSub.toAddSubgroup.isUniformAddGroup
  have : FirstCountableTopology Q.π.ASmooth := Q.π.withSeminorms_aSemi.firstCountableTopology
  have : ContinuousSMul ℝ Q.π.ASmooth :=
    inferInstanceAs (ContinuousSMul ℝ (Q.π.aSub.restrictScalars ℝ))
  have : LocallyConvexSpace ℝ Q.π.ASmooth :=
    Q.π.withSeminorms_aSemi.toLocallyConvexSpace
  refine (e.profile hs R ha).compare (e.profile hs R ha') b (fun i g => Q.π.aρ g (v i))
    (fun i g => by rw [Q.π.aVal_aρ, hv]) (fun i => Q.π.continuous_aρ _) ?_ h j
  intro i K hK
  obtain ⟨m, hm, hi⟩ := Levels.exists_level Q.π (v i)
  obtain ⟨k, hk, h'⟩ := Levels.translates hK hm
  exact ⟨Q.π.aLevel k, Levels.complete _ hk,
    fun t => ha.continuous_coeff (R.split hs) _ t hk, fun g hg => h' Q.π g hg hi⟩

include hs in
lemma compare (hA : A.Transfer) (ha : IsWave a) (ha' : IsWave a')
    (ht : Sampling (fun φ =>
      (∫⁻ t, ‖scalarWave a φ t‖ₑ ^ 2) ≤ ∫⁻ t, ‖scalarWave a' φ t‖ₑ ^ 2)) :
    (⨆ i, A.original.energy μ (e.field a i)) ≤ ⨆ i, A.original.energy μ (e.field a' i) :=
  iSup_le fun i => hA _ _ _ (e.good hs ha i) (e.good hs ha')
    (fun R => (e.profile hs R ha').tendsto)
    (fun hir R => e.tested hs R ha ha' ht hir i)

end Source.Evaluator

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
