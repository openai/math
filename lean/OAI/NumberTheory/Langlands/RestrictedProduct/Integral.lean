module

public import OAI.NumberTheory.Langlands.RestrictedProduct.Boxes
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Projection to finite stages; integration of restricted tensors
-/

public section

noncomputable section

open Filter Set Topology TopologicalSpace MeasureTheory
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.RestrictedProduct
open _root_.RestrictedProduct

variable {ι : Type*} {R : ι → Type*} {A : (i : ι) → Set (R i)}

local notation "P" => Πʳ i, [R i, A i]

namespace IsProductMeasure

variable [Countable ι] [∀ i, TopologicalSpace (R i)] [∀ i, MeasurableSpace (R i)]
  [∀ i, BorelSpace (R i)]
  {μ : (i : ι) → Measure (R i)} [∀ i, SigmaFinite (μ i)]
  {ν : Measure (RestrictedProduct R A cofinite)}

/-- Projection to a finite product on a stage, assuming unrestricted factors
include all indices where the default set has mass different from 1. -/
theorem measurePreserving_stage (h : IsProductMeasure A μ ν)
    (hA : ∀ i, IsOpen (A i)) {S : Finset ι} (hμ : ∀ i ∉ S, μ i (A i) = 1) :
    MeasurePreserving (fun x : P => fun i : S => x i)
      (ν.restrict (stage A S)) (Measure.pi fun i => μ i) := by
  classical
  let p := (fun x : P => fun i : S => x i)
  have mp : Measurable p := Measurable.of_eval (fun i => (RestrictedProduct.continuous_eval i.val).measurable)
  refine ⟨mp, Eq.symm (Measure.pi_eq ?_)⟩
  intro s ms
  rw [Measure.map_apply mp (.univ_pi ms), Measure.restrict_apply (mp (.univ_pi ms))]
  let t i := if h : i ∈ S then s ⟨i, h⟩ else A i
  have mt i : MeasurableSet (t i) := by
    unfold t
    split
    · exact ms _
    · exact (hA i).measurableSet
  have ht : ∀ᶠ i in cofinite, t i = A i :=
    mem_of_superset S.finite_toSet.compl_mem_cofinite (fun _ hi => dite_eq_right hi)
  have eq : (p ⁻¹' univ.pi s) ∩ stage A S = box A t := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_univ_pi, mem_stage]
    constructor
    · rintro ⟨hx, hx'⟩ i
      unfold t
      split
      · exact hx _
      · exact hx' i ‹_›
    · intro hx
      exact ⟨fun i => by simpa [p, t] using hx i, fun i hi => by simpa [t, hi] using hx i⟩
  rw [eq, box, h t mt ht, tprod_eq_prod (s := S)]
  · rw [← S.prod_attach]
    simp [t]
  · intro i hi
    simpa [t, hi] using hμ i hi

variable {𝕜 : Type*} [RCLike 𝕜]

theorem integral_stage (h : IsProductMeasure A μ ν)
    (hA : ∀ i, IsOpen (A i)) {S : Finset ι} (hμ : ∀ i ∉ S, μ i (A i) = 1)
    {f : ∀ i, R i → 𝕜} (hf : ∀ i ∈ S, Integrable (f i) (μ i)) {g : P → 𝕜}
    (hg : ∀ x ∈ stage A S, g x = ∏ i ∈ S, f i (x i)) :
    Integrable g (ν.restrict (stage A S)) ∧
      ∫ x in stage A S, g x ∂ν = ∏ i ∈ S, ∫ x, f i x ∂μ i := by
  let p := (fun x : P => fun i : S => x i)
  let m := Measure.pi (fun i : S => μ i)
  have mp : MeasurePreserving p _ m := h.measurePreserving_stage hA hμ
  let F (x : (i : S) → R i) := ∏ i : S, f i (x i)
  have hF : Integrable F m := Integrable.fintype_prod_dep fun i : S => hf i i.property
  have eq : g =ᵐ[ν.restrict (stage A S)] (fun x => F (p x)) := by
    filter_upwards [ae_restrict_mem
        (measurable_stage (fun i => (hA i).measurableSet) S)] with x hx
    rw [hg x hx]
    exact (S.prod_attach _).symm
  refine ⟨(mp.integrable_comp_of_integrable hF).congr eq.symm, ?_⟩
  rw [integral_congr_ae eq, ← integral_map mp.measurable.aemeasurable]
  · rw [mp.map_eq]
    unfold m F
    rw [integral_fintype_prod_eq_prod (fun i : S => f i)]
    exact S.prod_attach (fun i => ∫ x, f i x ∂μ i)
  · rw [mp.map_eq]
    exact hF.aestronglyMeasurable

private theorem event_stage (h : IsProductMeasure A μ ν)
    (hA : ∀ i, IsOpen (A i)) (hμ : ∀ᶠ i in cofinite, μ i (A i) = 1)
    {f : ∀ i, R i → 𝕜} (hf : ∀ i, Integrable (f i) (μ i))
    (h1 : ∀ᶠ i in cofinite, ∀ x ∈ A i, f i x = 1) :
    let g := fun x : P => ∏' i, f i (x i)
    ∀ᶠ S in atTop, Integrable g (ν.restrict (stage A S)) ∧
      (∫ x in stage A S, g x ∂ν = ∏ i ∈ S, ∫ x, f i x ∂μ i) ∧
      (∫ x in stage A S, ‖g x‖ ∂ν = ∏ i ∈ S, ∫ x, ‖f i x‖ ∂μ i) := by
  intro g
  obtain ⟨T, hT⟩ := exists_finset_of_cofinite (hμ.and h1)
  filter_upwards [eventually_ge_atTop T] with S hS
  have hm i (hi : i ∉ S) := (hT i (mt (@hS i) hi)).1
  have hg (x : P) (hx : x ∈ stage A S) : g x = ∏ i ∈ S, f i (x i) :=
    tprod_eq_prod fun i hi => (hT i (mt (@hS i) hi)).2 _ ((mem_stage ..).mp hx i hi)
  obtain ⟨h₁, h₂⟩ := h.integral_stage hA hm (fun i _ => hf i) hg
  refine ⟨h₁, h₂,
    (h.integral_stage hA hm (f := fun i x => ‖f i x‖) (g := fun x => ‖g x‖)
      (fun i _ => (hf i).norm) ?_).2⟩
  intro x hx
  rw [hg x hx, norm_prod]

private theorem cover (hA : ∀ i, IsOpen (A i)) : AECover ν atTop (stage A) := by
  refine ⟨Eventually.of_forall (fun x => ?_), measurable_stage (fun i => (hA i).measurableSet)⟩
  obtain ⟨S, hS⟩ := mem_iUnion.mp ((iUnion_stage A).ge (mem_univ x))
  exact (eventually_ge_atTop S).mono fun _ h => monotone_stage A h hS

variable {f : ∀ i, R i → 𝕜}

theorem hasProd_integral (h : IsProductMeasure A μ ν)
    (hA : ∀ i, IsOpen (A i)) (hμ : ∀ᶠ i in cofinite, μ i (A i) = 1)
    (hf : ∀ i, Integrable (f i) (μ i)) (h1 : ∀ᶠ i in cofinite, ∀ x ∈ A i, f i x = 1)
    (hg : Integrable (fun x => ∏' i, f i (x i)) ν) :
    HasProd (fun i => ∫ x, f i x ∂μ i) (∫ x, ∏' i, f i (x i) ∂ν) :=
  ((cover hA).integral_tendsto_of_countably_generated hg).congr'
    ((h.event_stage hA hμ hf h1).mono (fun _ hs => hs.2.1))

theorem integrable_tprod_iff (h : IsProductMeasure A μ ν)
    (hA : ∀ i, IsOpen (A i)) (hμ : ∀ᶠ i in cofinite, μ i (A i) = 1)
    (hf : ∀ i, Integrable (f i) (μ i)) (h1 : ∀ᶠ i in cofinite, ∀ x ∈ A i, f i x = 1) :
    Integrable (fun x => ∏' i, f i (x i)) ν ↔ Multipliable (fun i => ∫ x, ‖f i x‖ ∂μ i) := by
  have he := h.event_stage hA hμ hf h1
  constructor
  · intro hg
    exact ⟨_, ((cover hA).integral_tendsto_of_countably_generated hg.norm).congr'
      (he.mono (fun _ hs => hs.2.2))⟩
  · rintro ⟨I, hI⟩
    apply (cover hA).integrable_of_integral_norm_tendsto I
    · intro S
      obtain ⟨T, hT, hT'⟩ := ((eventually_ge_atTop S).and he).exists
      exact hT'.1.mono_measure (Measure.restrict_mono (monotone_stage A hT) le_rfl)
    · exact Tendsto.congr' (he.mono (fun _ hs => hs.2.2.symm)) hI

theorem integral_tprod (h : IsProductMeasure A μ ν)
    (hA : ∀ i, IsOpen (A i)) (hμ : ∀ᶠ i in cofinite, μ i (A i) = 1)
    (hf : ∀ i, Integrable (f i) (μ i)) (h1 : ∀ᶠ i in cofinite, ∀ x ∈ A i, f i x = 1)
    (hprod : Multipliable (fun i => ∫ x, ‖f i x‖ ∂μ i)) :
    Integrable (fun x => ∏' i, f i (x i)) ν ∧
      HasProd (fun i => ∫ x, f i x ∂μ i) (∫ x, ∏' i, f i (x i) ∂ν) := by
  have hg := (h.integrable_tprod_iff hA hμ hf h1).mpr hprod
  exact ⟨hg, h.hasProd_integral hA hμ hf h1 hg⟩

end IsProductMeasure

end OAI.NumberTheory.Langlands.RestrictedProduct
