module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeCurrent
import OAI.NumberTheory.Langlands.AG.Space.BoxMap
import OAI.NumberTheory.Langlands.AG.IsoAbove.IsoEtale

/-!
# Generic chart geometry
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Farm.Skiff.Valid

variable {R : Roster} {S : Shape R} {O : Layer S}
variable [ChowBM R.k] [Biv (Space R.k)] [ChartChow R.k] [Good (pt R.k)]
variable {M : Farm O} {P : Payload R.k} {W : M.Skiff P} (h : W.Valid)

include h

lemma iso_coords :
    IsoAbove W.coords (ptMap prod.fst ⁻¹' (ptMap prod.fst ⁻¹' R.generic)) := by
  refine IsoAbove.comp (f := W.pair) ?_
    (h.layer.iso.base (pb_portage P.space O.forget))
  exact h.iso.mono (by rintro (⟨⟩); exact id)

lemma chart_coords {X : Space R.k} {u : X ⟶ M.space}
    (hu : PQPChart u) (hg : Set.range (ptMap (u ≫ W.base)) ⊆ O.generic)
    (ho : IsOpen R.generic) :
    PQPChart (u ≫ W.coords) := by
  refine ⟨hu.1, h.iso_coords.etale_comp ((ho.preimage (continuous_ptMap _)).preimage
    (continuous_ptMap _)) hu.etale ?_⟩
  rintro _ ⟨x,rfl⟩
  have hx := hg ⟨x,rfl⟩
  cases x
  exact hx

end Farm.Skiff.Valid
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
