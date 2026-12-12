module

public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Induction
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart
public import Mathlib.GroupTheory.Torsion

/-! Étale cohomology on excision squares. -/

public section

namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry CategoryTheory

universe u

class EtExcision : Prop where
  isCart {X Y Z W : Scheme.{0}} {i : Z ⟶ X} {f : Y ⟶ X} {g : W ⟶ Z} {j : W ⟶ Y}
    (sq : IsPullback g j i f) (he : IsExcision i f)
    {A : Type u} [AddCommGroup A] (h : IsAddTorsion A) :
    Cx.IsCart (Et.pull A i) (Et.pull A f) (Et.pull A g) (Et.pull A j)

end OAI.NumberTheory.Transcendence
