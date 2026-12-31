module

public import OAI.NumberTheory.Langlands.Plaque.Geo.LastGeometry
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Folio.PatrolReceipt
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Folio.PatrolGazette
import OAI.NumberTheory.Langlands.Plaque.Geo.LastTransversal

/-!
# Completed measures: reading the list

Applying the Patrol list interpretation directly, but on labels and
offsets with the completed measures; thus masks, for example, can
be literally any bounded (relatively compact) sets with null frontier.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Plaque

variable {J D H : Type} [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
    {G : Geo J D H} [Group J] [MulAction Jᵐᵒᵖ D] [Group H]
    [TopologicalSpace J] [TopologicalSpace D] [TopologicalSpace H]

variable [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
    [SecondCountableTopology J] [BorelSpace J]
    [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [BorelSpace H]
    (ok : G.OK)

variable [Nonempty D] {X : Type}
include ok

lemma foliated_completion : Foliated G.completion where
  vol_pos := ok.vol_pos
  small_tube co a := (ok.completion_tube co a).1
  tube_eq {K} co {a} := (ok.completion_tube co a).2.2
  split co large fix := by
    obtain ⟨a,r,-,more⟩ := ok.completion_countable_tubes co large fix
      (fun _ => univ) (fun _ => univ_mem)
    exact ⟨a,r,more⟩

namespace WallTest

theorem HasList.folio_completion [SMul J X] {ξ ε c d j}
    {T : WallTest G.completion.plaques X}
    (h : T.HasList ξ ε c d j)
    (hw : ∀ r, T.wt r = G.completion.plaques.μ r.S / G.vol.real r.K) :
    ∃ L : Folio G.completion X, T.FolioWorks ξ ε c d j L := by
  have := ok.completion_measurableMul
  refine h.filed ok.completion (foliated_completion ok)
    (fun s => (ok.completion.matches.large s).mp) ?_
  intro r
  rw [hw,ok.completion.matches.μ]
  rfl

end WallTest

namespace Folio

open Topology.Langlands

variable [MulAction J X] {A : Type}

theorem chart_partition_completion {U : Subgroup J} (co : IsCO U)
    [Countable A] (Z : A → Set X)
    (bd : ∀ a, BoundedPiece J (Z a)) (cov : ∀ x, ∃ a, x ∈ Z a) :
    ∃ (ι : Type) (q : ι → Chart G.completion X), Countable ι ∧ Packing q ∧ Cover q ∧
      (∀ i, ∃ a, (q i).lot ⊆ Z a) ∧
      (∀ i x y, (∀ (g : J) a, g • x ∈ Z a ↔ g • y ∈ Z a) →
        (x ∈ (q i).lot ↔ y ∈ (q i).lot)) := by
  obtain ⟨ι,q,c,p,h,t⟩ := chart_partition ok co Z bd cov
  exact ⟨ι, fun i => ⟨(q i).foot.completion,(q i).lot,(q i).bounded⟩,c,p,h,t⟩

end Folio
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
