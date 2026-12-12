module

public import OAI.NumberTheory.Transcendence.Deep.Et.Map

/-! Squares to étale sites (orientation for BC). -/

public section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.EtSite

variable {X Y X' Y' : Scheme.{0}}
variable {j : X' ⟶ X} {g : X' ⟶ Y'} {f : X ⟶ Y} {i : Y' ⟶ Y}

theorem square (s : CommSq j g f i) :
    (map i).comp (map g) = (map f).comp (map j) := by
  rw [← map_comp, ← map_comp, s.w]

theorem cart (s : IsPullback j g f i) :
    (map i).comp (map g) = (map f).comp (map j) :=
  square s.toCommSq

end OAI.NumberTheory.Transcendence.EtSite
