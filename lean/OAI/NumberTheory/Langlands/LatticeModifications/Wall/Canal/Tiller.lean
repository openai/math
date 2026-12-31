module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Channel.Palm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz

/-!
# # Comparing grounded maps on an arch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape Portico

variable {R : Roster} {S S' : Shape R} {O : Layer S} {n : ℕ}
  {T : Trait S} {T' : Trait S'}
  {M : Model O T} {U : Space R.k} {src : U ⟶ M.space}
  {L : Layer S} {X : Model L T} {V : Space R.k} {v : V ⟶ X.space}

def bank (M : Model O T) (src : U ⟶ M.space) :=
  (M.special.gd.restrictMap (M.gate src)).trans M.special.baseMap

variable [ReelBase R] (P : Arch M (.plain S' n) T' src)
  (s : Shift X v M src)
  {b : ℕ} {p : Eon} {hi : p.Valid S b} {i : R.I}
  (m : L.reed.Map (hi.reed i Unit))

lemma tend (le : (p.l : ℕ∞) ≤ O.level) :
    s.spMap.arr ≫ (bank M src).arr ≫ (S.forgetMap le).arr =
      (hi.grounded i ((channel P s).high m)).arr := by
  have up := s.map.special.arr_low le
  rw [Special.lowMap_arr,Special.lowMap_arr] at up
  change (X.special.gd.restrictMap (X.gate v)).arr ≫ s.map.special.gdMap.arr ≫
    M.special.baseMap.arr ≫ (S.forgetMap le).arr = _
  rw [up]
  refine hom_ext fun A x => Reframe.Arrow.ext ?_ ?_
  · exact (m.base _).symm
  exact (Actor.lower_refl _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
