module

public import OAI.RepresentationTheory.Langlands.InductionCosetSection
public import Mathlib.Topology.Algebra.Group.Quotient

/-! Continuity for the cocycle from coset representatives. -/

public section

namespace OAI.RepresentationTheory.Langlands.CosetSection

open Topology

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] {f : H →* G}

lemma continuous_tail (s : CosetSection f) (hf : IsOpenEmbedding f) : Continuous s.tail := by
  have : DiscreteTopology (G ⧸ f.range) :=
    QuotientGroup.discreteTopology_iff.mpr hf.isOpen_range
  have hs : Continuous (fun g : G => s ↑g) :=
    continuous_of_discreteTopology.comp QuotientGroup.continuous_mk
  apply hf.isInducing.continuous_iff.mpr
  exact (hs.inv.mul continuous_id).congr (fun g => (eq_inv_mul_iff_mul_eq.mpr (s.mul_tail g)).symm)

lemma continuous_cocycle (s : CosetSection f) (hf : IsOpenEmbedding f) (i : G ⧸ f.range) :
    Continuous (fun g => s.cocycle g i) :=
  (s.continuous_tail hf).comp (continuous_id.mul continuous_const)

end OAI.RepresentationTheory.Langlands.CosetSection
