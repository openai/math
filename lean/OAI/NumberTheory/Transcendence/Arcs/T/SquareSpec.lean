module

public import OAI.NumberTheory.Transcendence.Arcs.T.Pair

/-! A corroboration of the explicit square-torus description in Pair.
Also spells out the periods and saddle connection holonomies for general
lattices obtained from it. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arcs.T.Square
open Surface SL2
open Curves (πpath)
open scoped unitInterval

/-- The unimodular lattice `g ℤ²`. -/
def lattice (g : G) : Set ℂ :=
  {v | ∃ a b : ℤ, v = act g (a + b * Complex.I)}

structure Bridge : Prop where
  lift ⦃x y : X⦄ (p : Path x y) : ∃ f : C(I, ℂ), ∀ t, proj (f t) = p t
  exists_unique : ∃! α, IsSquare α
  examples (α) (h : IsSquare α) {C : Cone} (R : Realization profile C) :
    α.area = 1 ∧ ∀ g : G, ∃ β : Raw profile,
      R.q β = g • R.q α ∧
      (∀ ⦃x y⦄ (p : πpath x y), β.c.ev p = act g (α.c.ev p)) ∧
      β.area = 1 ∧
      Set.range (fun p : Path (0 : X) 0 => β.c.ev (.mk p)) = lattice g ∧
      ∀ v, (∃ p : Path (0 : X) 0, β.Saddle p ∧ β.c.ev (.mk p) = v) ↔
        v ∈ lattice g ∧ ∀ t : ℝ, 0 < t → t < 1 → t • v ∉ lattice g

end OAI.NumberTheory.Transcendence.Arcs.T.Square
