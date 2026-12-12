module

public import OAI.NumberTheory.Transcendence.Arith.Thesis.Integration
public import OAI.NumberTheory.Transcendence.Arith.Thesis.Unfold
public import OAI.NumberTheory.Transcendence.Arith.Thesis.Psi
public import OAI.NumberTheory.Transcendence.Arith.Adele.Ideal
public import OAI.NumberTheory.Transcendence.Arith.Thesis.LocalHaar

/-! # Adelic measures and fundamental domains
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Adele

variable (K)

lemma exists_dx : ∃ μ : Measure (Adele K), μ.IsAddHaarMeasure ∧ RProd.Projective μ Place.dx := by
  let A (v : Place K) := v.subring.toAddSubgroup
  obtain ⟨μ, hμ, h⟩ := RProd.exists_normalized_addHaar (A := A)
    (Place.eventually_not_isInf.mono fun v => v.isCompact_subring) Place.dx
  exact ⟨μ, hμ, RProd.projective_of_addHaar (A := A) μ _ Place.eventually_dx_subring h⟩

def dx : Measure (Adele K) := (exists_dx K).choose

instance : (dx K).IsAddHaarMeasure := (exists_dx K).choose_spec.1

lemma projective : RProd.Projective (dx K) Place.dx := (exists_dx K).choose_spec.2

def principalEquiv : K ≃ principal K :=
  Equiv.ofInjective _ (algebraMap K (Adele K)).injective

instance principal_countable : Countable (principal K) := countable_of_Lindelof_of_discrete

lemma exists_domain :
    ∃ s, IsAddFundamentalDomain (principal K) s (dx K) ∧ dx K s ≠ ⊤ := by
  obtain ⟨S, hc, hS⟩ := compact_reps K
  obtain ⟨s, hs, hm, hu⟩ := Thesis.tile_add (principal K) S hc.measurableSet fun x => by
    obtain ⟨a, ha⟩ := hS x
    exact ⟨-(principalEquiv K a), by
      change -(algebraMap _ _ a) + x ∈ S
      rwa [add_comm, ← sub_eq_add_neg]⟩
  exact ⟨s, .mk' hm.nullMeasurableSet hu, ((measure_mono hs).trans_lt hc.measure_lt_top).ne⟩

lemma compact_quotient : CompactSpace (Adele K ⧸ principal K) := by
  obtain ⟨S, hc, hS⟩ := compact_reps K
  let q := QuotientAddGroup.mk' (principal K)
  have he : q '' S = univ := by
    apply eq_univ_of_forall
    rintro ⟨x⟩
    obtain ⟨a, ha⟩ := hS x
    have hq : q (algebraMap _ _ a) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩
    exact ⟨_, ha, by rw [map_sub, hq, sub_zero]; rfl⟩
  exact ⟨he ▸ hc.image (show Continuous q from QuotientAddGroup.continuous_mk)⟩

end Adele

lemma Place.eventually_dmul_one :
    ∀ᶠ v : Place K in cofinite, v.dmul v.subgroup = 1 :=
  Place.eventually_iff_fin.mpr (.of_forall Place.dmul_units)

namespace Idele

variable (K)

lemma correct_volume : CorrectVolume (dmul K) := by
  unfold dmul
  split
  · next h => exact h.choose_spec.2
  · next h =>
    exact (h (RProd.exists_normalized_haar (A := Place.subgroup)
      (Place.eventually_not_isInf.mono fun v => v.isCompact_subgroup) Place.dmul)).elim

lemma projective : RProd.Projective (dmul K) Place.dmul :=
  RProd.projective_of_haar (A := Place.subgroup) _ _ Place.eventually_dmul_one (correct_volume K)

def principalEquiv : Kˣ ≃ (diag (K := K)).range :=
  Equiv.ofInjective _ diag_injective

instance principal_countable : Countable (diag (K := K)).range := countable_of_Lindelof_of_discrete

lemma domain : IsFundamentalDomain (diag (K := K)).range (fund K) (dmul K) := by
  obtain ⟨s, -, hm, hu⟩ := Thesis.tile (diag (K := K)).range univ MeasurableSet.univ
    (fun _ => ⟨1, trivial⟩)
  exact Classical.epsilon_spec (show ∃ t, IsFundamentalDomain (diag (K := K)).range t (dmul K)
    from ⟨s, .mk' hm.nullMeasurableSet hu⟩)

variable {K}

lemma periodize_unfold {f : Idele K → ℂ} (hf : Integrable f (dmul K)) :
    Integrable (periodize f) (classSlice K) ∧
    ((∫ t, periodize f t ∂classSlice K) = ∫ t, f t ∂dmul K) ∧
    (∫ t, ‖periodize f t‖ ∂classSlice K) ≤ ∫ t, ‖f t‖ ∂dmul K := by
  have he : periodize f = fun t => ∑' x, f (principalEquiv K x • t) := by
    funext t
    apply tsum_congr
    intro x
    rw [mul_comm]
    rfl
  rw [he]
  have h := Thesis.unfold_periodize (domain K) (principalEquiv K) hf
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Principal invariance. -/
def Periodic {E : Type*} (F : Idele K → E) : Prop :=
  ∀ (t : Idele K) (x : Kˣ), F (t * diag x) = F t

lemma Periodic.smul {E : Type*} {F : Idele K → E} (h : Periodic F)
    (x : (diag (K := K)).range) (t : Idele K) : F (x • t) = F t := by
  obtain ⟨_, x, rfl⟩ := x
  change F (diag x * t) = _
  rw [mul_comm, h]

lemma Periodic.shift {F : Idele K → ℂ} (h : Periodic F) (a : Idele K) :
    (Integrable (fun t => F (a * t)) (classSlice K) ↔ Integrable F (classSlice K)) ∧
    (∫ t, F (a * t) ∂classSlice K) = ∫ t, F t ∂classSlice K :=
  Thesis.shift (domain K) F h.smul a

lemma Periodic.invert {F : Idele K → ℂ} (h : Periodic F) :
    (Integrable (fun t => F t⁻¹) (classSlice K) ↔ Integrable F (classSlice K)) ∧
    (∫ t, F t⁻¹ ∂classSlice K) = ∫ t, F t ∂classSlice K :=
  Thesis.invert (domain K) F h.smul

end Idele

namespace Thesis

lemma tensorMul_integrals (f : ∀ v : Place K, v.Completionˣ → ℂ)
    (hi : ∀ v, Integrable (f v) v.dmul)
    (he : ∀ᶠ v in cofinite,
      f v = (v.subgroup : Set _).indicator (fun _ => 1)) :
    Integrable (tensorMul f) (Idele.dmul K) ∧
    (∫ t, tensorMul f t ∂Idele.dmul K) = (∏ᶠ v, ∫ x, f v x ∂v.dmul) ∧
    (∫ t, ‖tensorMul f t‖ ∂Idele.dmul K) = ∏ᶠ v, ∫ x, ‖f v x‖ ∂v.dmul :=
  (Idele.projective K).integral_basic f hi (by
    filter_upwards [he, Place.eventually_dmul_one] with v hv hm
    exact ⟨v.isOpen_subgroup.measurableSet, hm, hv⟩)

end Thesis
end OAI.NumberTheory.Transcendence.Arith
