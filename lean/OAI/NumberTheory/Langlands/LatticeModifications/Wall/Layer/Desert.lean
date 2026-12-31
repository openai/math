module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Soundings
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Still

/-! # The bare observation -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer
open AG Space _root_.CategoryTheory

variable {R : Roster} (S : Shape R) (D : Setting R) (m : ℕ)


lemma grains : Nonempty D.Stone := by
  cases isEmpty_or_nonempty D.D
  · have := D.plaques.add D.plaques.alg.univ_mem D.plaques.alg.univ_mem
      (by simp : Disjoint (Set.univ : Set D.D) Set.univ)
    simp [D.plaques.total] at this
  · exact ⟨D.plaques.diagram (Classical.ofNonempty)⟩

public theorem desert [ChartedAPI R.k] [CourtyardAPI R.k] :
    (plain S m).Valid ∧ Nonempty (Reading D (plain S m)) := by
  refine ⟨⟨(R.line_pqp.prod (S.atlas_pqp m)).charted, fun _ _ h => h.etale,
    IsoAbove.of_isIso (𝟙 _) _⟩,?_⟩
  exact ⟨{
    pick := fun x _ => ⟨((0 : R.Coord _), (S.forget le_top).app x.x),rfl⟩
    base := fun _ _ => rfl
    map := fun f x _ => inj_spBase ((S.forget le_top).naturality f x.x).symm
    reframe := fun x _ _ h => inj_spBase (h.forget_act le_top x.x).symm
    shift := fun _ _ _ => rfl
    lc := fun _ _ => isOpen_const
    surj := fun _ _ e => ⟨(grains D).some,inj_spBase e.symm⟩ }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer
