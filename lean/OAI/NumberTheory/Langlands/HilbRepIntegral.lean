module

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import OAI.NumberTheory.Langlands.HilbRepDefs

/-!
# Integrating representations

We define `π.op μ f` by integrating the action with weight `f`. For convenience, the
definition does not require integrability hypotheses; it is characterized by the
pointwise formula whenever the vector-valued integrals exist.

We first give the generic `pointInt` for integrating a family of operators on each
vector separately, without requiring Bochner integration in operator norm. Continuity
is automatic if the domain is e.g. Fréchet.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace OAI.NumberTheory.Langlands

section

variable {E F α : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [MeasurableSpace α]

/-- Integrate after applying to any vector, when well-defined and continuous. -/
def pointInt (μ : Measure α) (T : α → E →L[ℂ] F) : E →L[ℂ] F :=
  Classical.epsilon fun L => ∀ x, L x = ∫ a, T a x ∂μ

variable [SequentialSpace E] [BarrelledSpace ℂ E] {μ : Measure α} {T : α → E →L[ℂ] F}

lemma continuous_integral_norm_clm (h : ∀ x, Integrable (fun a => T a x) μ) :
    Continuous fun x => ∫ a, ‖T a x‖ ∂μ := by
  -- Fatou gives a lower semicontinuous seminorm.
  let p : Seminorm ℂ E := Seminorm.of (fun x => ∫ a, ‖T a x‖ ∂μ)
    (by
      intro x y
      rw [← integral_add (h x).norm (h y).norm]
      refine integral_mono (h _).norm ((h x).norm.add (h y).norm) fun a => ?_
      change ‖T a (x + y)‖ ≤ _
      rw [map_add]
      exact norm_add_le ..)
    (by
      intro c x
      simp only [map_smul, norm_smul, integral_const_mul])
  refine p.continuous_of_lowerSemicontinuous
    (lowerSemicontinuous_iff_isClosed_preimage.mpr fun c => IsSeqClosed.isClosed ?_)
  intro u x hu hx
  change ∀ n, p (u n) ≤ c at hu
  change p x ≤ c
  have hc := (apply_nonneg p (u 0)).trans (hu 0)
  have pe (y) : p y ≤ c ↔ eLpNorm (fun a => T a y) 1 μ ≤ ENNReal.ofReal c := by
    rw [eLpNorm_one_eq_lintegral_enorm (h y).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (h y), ENNReal.ofReal_le_ofReal_iff hc]
    rfl
  exact (pe x).mpr (Lp.eLpNorm_le_of_ae_tendsto
    (Eventually.of_forall fun n => (pe (u n)).mp (hu n))
    (fun n => (h _).aestronglyMeasurable) (h x).aestronglyMeasurable
    (Eventually.of_forall fun a => ((T a).continuous.tendsto x).comp hx))

lemma pointInt_apply [IsTopologicalAddGroup E] (h : ∀ x, Integrable (fun a => T a x) μ)
    (x : E) : pointInt μ T x = ∫ a, T a x ∂μ := by
  let L : E →ₗ[ℂ] F :=
    { toFun := fun x => ∫ a, T a x ∂μ
      map_add' := by intro x y; simp only [map_add, integral_add (h x) (h y)]
      map_smul' := by intro c y; simp only [map_smul, integral_smul, RingHom.id_apply] }
  have hc : Continuous L := by
    apply continuous_of_continuousAt_zero
    rw [ContinuousAt, map_zero]
    refine squeeze_zero_norm (fun x => ?_) (a := fun x => ∫ a, ‖T a x‖ ∂μ) ?_
    · exact norm_integral_le_integral_norm _
    · simpa using (continuous_integral_norm_clm h).tendsto 0
  have ex : ∃ L : E →L[ℂ] F, ∀ y, L y = ∫ a, T a y ∂μ :=
    ⟨⟨L, hc⟩, fun _ => rfl⟩
  exact Classical.epsilon_spec ex x

end

namespace HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G] (π : HilbRep G) [MeasurableSpace G]

/-- Integrated action, with no inverse. Unspecified outside pointwise integrability. -/
def op (μ : Measure G) (f : G → ℂ) : π →L[ℂ] π :=
  pointInt μ fun g => f g • π.ρ g

lemma op_apply {μ : Measure G} {f : G → ℂ}
    (h : ∀ x, Integrable (fun g => f g • π.ρ g x) μ) (x : π) :
    π.op μ f x = ∫ g, f g • π.ρ g x ∂μ :=
  pointInt_apply (T := fun g => f g • π.ρ g) h x

end HilbRep

end OAI.NumberTheory.Langlands
