module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

/-!
# Every normal projective model is nice
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}


namespace Crewed

class WardLaw (S : Shape R) : Prop where
  vertical {O : Layer S} {T} {M : Model O T} (m : M.Valid) (n : NormalP M.space)
    (L : QC.Line M.space) : ∃ V : VLine M.param, V.line.val = L

end Crewed

lemma Model.Valid.nice [Crewed.WardLaw S] {M : Model O T} (m : M.Valid)
    (n : NormalP M.space) {L : QC.Line M.space} (a : RelAmple M.map L) :
    M.Nice := by
  obtain ⟨V,rfl⟩ := Crewed.WardLaw.vertical m n L
  exact ⟨⟨m,V,a⟩,n⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
