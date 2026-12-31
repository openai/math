module

public import OAI.NumberTheory.Langlands.UnipPeriodAPI
import OAI.NumberTheory.Langlands.AdelicRational
import OAI.NumberTheory.Langlands.Blocks.UnipotentBox
import OAI.NumberTheory.Langlands.HaarDiscrete

/-!
# Probability normalizations of unipotent adelic quotients

Reduce to the additive fundamental domain theorem. In unipotent coordinates
one takes the product box whose fundamental domain property is triangular.
-/

open MeasureTheory Topology Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands

variable (F : Type) [Field F] [NumberField F]

/-- Existence of a bounded additive adelic fundamental domain of volume 1. -/
@[expose] public def Adele.HasDomain : Prop :=
  ∃ D : Set (Adele F), MeasurableSet D ∧ IsCompact (closure D) ∧
    (haar F) D = 1 ∧ ∀ x, ∃! a, algebraMap F (Adele F) a + x ∈ D

lemma IsDQHaar.measure_univ_of_domain {G H : Type*} [Group G] [Group H] {i : H →* G}
    [MeasurableSpace G] {dg ν : Measure G} (h : IsDQHaar i dg ν) {D : Set G}
    (mD : MeasurableSet D) (cover : ∀ g, ∃ a, i a * g ∈ D)
    (disj : ∀ {g a}, g ∈ D → i a * g ∈ D → a = 1) :
    ν Set.univ = dg D := by
  rw [← lintegral_indicator_one mD, h.lintegral (measurable_one.indicator mD),
    ← lintegral_one]
  refine lintegral_congr fun g ↦ ?_
  obtain ⟨a, ha⟩ := cover g
  rw [tsum_eq_single a, Set.indicator_of_mem ha]; rfl
  intro b hb
  rw [Set.indicator_of_notMem]
  intro h'
  apply hb
  rw [← mul_inv_eq_one]
  exact disj ha (by simpa [mul_assoc])

public lemma Adele.HasDomain.haveUnipotentDHaar {F : Type} [Field F] [NumberField F]
    (h : HasDomain F) : HaveUnipotentDHaar F where
  unipotent s := by
    obtain ⟨D, mD, cD, vol, dom⟩ := h
    have : SecondCountableTopology (s.unipotent (Adele F)) :=
      IsInducing.secondCountableTopology IsInducing.subtypeVal
    have hd := s.discreteEmbedding_unipotent F
    have hq := isDQHaar_dQHaar hd (s.unipotentHaar (haar F))
    have cv := s.exists_mul_mem_unipotentBox _ (fun x ↦ (dom x).exists)
    constructor
    · constructor
      change dQHaar _ _ _ = 1
      have mp := s.measurePreserving_unipotentEquiv (haar F)
      rw [hq.measure_univ_of_domain _ cv]
      · rw [s.unipotentBox_eq, mp.measure_preimage
          (MeasurableSet.nullMeasurableSet (.univ_pi fun _ ↦ mD)), Measure.pi_pi]
        simp [vol]
      · exact fun {_ _} ↦ s.eq_one_of_mul_mem_unipotentBox _
          (fun a x hx ha ↦ (dom x).unique ha (by simpa))
      · rw [s.unipotentBox_eq]
        exact mp.measurable (.univ_pi fun _ ↦ mD)
    · refine ⟨_, s.isCompact_unipotentBox cD, fun x ↦ ?_⟩
      obtain ⟨a, ha⟩ := cv x
      exact ⟨_, ⟨a, rfl⟩, fun p ↦ subset_closure (ha p)⟩
    · intro f hf hp y
      exact (hq.right_unimodular hd hf.stronglyMeasurable
        (fun a ↦ hp _ ⟨a, rfl⟩) y).integral_eq

end OAI.NumberTheory.Langlands
