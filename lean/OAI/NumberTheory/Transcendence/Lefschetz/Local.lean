module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Scalar
public import OAI.NumberTheory.Transcendence.Lefschetz.Space

/-! # Local vanishing principle (interface) -/

public section

open CategoryTheory Set

namespace OAI.NumberTheory.Transcendence.Cell

open Betti SpaceOver

universe v u

/-- Singular cohomology of a diagram (cell) over a space vanishes in degree
`n` under a local criterion on the base: about each point, a neighbourhood `u`
giving vanishing over `u` in degree `n`, and vanishing in degree `n-1` over
**every open subset** of `u`. -/
class LocalVanishing : Prop where
  vanish {B : Type} [TopologicalSpace B] {C : Type u} [Category.{v} C]
    (X : Cell C) (D : C ⥤ SpaceOver B) (A : Type) [AddCommGroup A] (n : ℤ)
    (h : ∀ b, ∃ u, b ∈ u ∧ IsOpen u ∧ Subsingleton (X.HS (D ⋙ onSet u) A n) ∧
      ∀ v, v ⊆ u → IsOpen v → Subsingleton (X.HS (D ⋙ onSet v) A (n - 1))) :
    Subsingleton (X.HS (D ⋙ SpaceOver.forget B) A n)

end OAI.NumberTheory.Transcendence.Cell
