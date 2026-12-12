module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Post
public import OAI.NumberTheory.Transcendence.Geo.Limit.BasicFacts
import OAI.NumberTheory.Transcendence.Geo.Spread.CellExamples

/-! Restriction to ℚ after descent. -/

public section

namespace OAI.NumberTheory.Transcendence.Cell

open AlgebraicGeometry

theorem ForgetToQ.assemblyStep [Spread.BasicFacts.{0}] : ForgetToQ where
  exists_surj {k} _ _ _ X := by
    obtain ⟨K,_,_,a,Y,_,⟨e⟩⟩ := Spread.cell_descends_nf X @IsSeparated (fun _ => inferInstance)
    let f : Along X Y (Sp.map a) := (Y.bc _).lcomp e.hom
    have hf : f.IsCart := (Y.isCart_bc _).lcomp _
    refine ⟨Y.postQ, f.comp' Y.toPostQ _ (Subsingleton.elim ..), ?_⟩
    intro R _ i s t x
    obtain ⟨y,rfl⟩ := (hf.bijective_pullB R i (s := s) rfl).2 x
    obtain ⟨z,rfl⟩ := Y.surjective_pullB_toPostQ t R i _ y
    exact ⟨z, Along.pullB_comp' ..⟩

end OAI.NumberTheory.Transcendence.Cell
