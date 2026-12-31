module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Hold
public import OAI.AlgebraicGeometry.Langlands.CFF.FunctionField.ResidueFactorization

/-! A locating map reaching a moving point cannot factor through residue. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open AlgebraicGeometry.Langlands
open _root_.CategoryTheory AG Space

lemma Moves.deep {R : Roster} {S : Shape R} {O : Layer S} {Y : Special O}
    {D : CFF.FunctionField R.k} {w : D.Places} {A : R.Alg} [IsReduced A]
    {x : RootPt Y A} (h : Moves x) {y : RootPt Y (D.Loc w)}
    {p : D.Loc w ⟶ A} (hp : Rel x (y.map p)) :
    Function.Injective p := by
  by_contra he
  rw [CFF.FunctionField.collapse_loc p he, RootPt.map_comp] at hp
  exact h ⟨_,hp⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
