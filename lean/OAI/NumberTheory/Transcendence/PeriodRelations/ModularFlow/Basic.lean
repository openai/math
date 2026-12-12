module

public import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Modular

/-!
# Modular inequality

Statement, paper 7 prop:T-modular. Also modulo two consequence and eq:T-width.
All angles (with fixed tie-break). Ports can be numbered in
any order. Arclength integral uses the usual angle parametrization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow

open Tensor Tensor.Flat TensorCost MeasureTheory
open scoped Classical RealInnerProductSpace

/-- Angle variable in one turn. Use `/2` on the integral for half arclength. -/
def turn : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))

def dir (t : ℝ) : Plane := !₂[Real.cos t, Real.sin t]

structure Block where
  k : ℕ
  m : ℕ
  M : Matrix (Fin k) (Fin m) ℤ
  rank : LinearIndependent ℚ fun i => (fun j => (M i j : ℚ))
  minors (cols : Fin k ↪o Fin m) :
    let d := (M.submatrix id cols).det
    d ≠ 0 → d = 1 ∨ d = -1
  site : Fin m → Plane
  tie : Equiv.Perm (Fin m)
  D : Type
  [group : AddCommGroup D]
  [finite : Fintype D]

attribute [instance] Block.group Block.finite

namespace Block

variable (B : Block)

def word (s : Fin B.m → B.D) : Prop :=
  ∃ p : Fin B.k → B.D, ∀ i, s i = ∑ r, B.M r i • p r

def col (i : Fin B.m) : Fin B.k → ℚ := fun r => B.M r i

def earlier (g : Plane) (j i : Fin B.m) : Prop :=
  ⟪B.site i, g⟫ < ⟪B.site j, g⟫ ∨ (⟪B.site i, g⟫ = ⟪B.site j, g⟫ ∧ B.tie j < B.tie i)

def pivot (g : Plane) (i : Fin B.m) : Prop :=
  B.col i ∉ Submodule.span ℚ (B.col '' {j | B.earlier g j i})

end Block

structure Tile where
  n : ℕ
  block : Fin n → Block

namespace Tile

variable (T : Tile)

abbrev Port := Σ b : Fin T.n, Fin (T.block b).m
abbrev D (i : T.Port) := (T.block i.1).D
abbrev X := ∀ i : T.Port, T.D i

def site (i : T.Port) := (T.block i.1).site i.2
def pivot (g : Plane) (i : T.Port) := (T.block i.1).pivot g i.2

def word (x : T.X) : Prop := ∀ b, (T.block b).word (fun i => x ⟨b, i⟩)

def Y (x : T.X) : ℂ := if T.word x then 1 else 0

def sites : Finset Plane := Finset.univ.image T.site

def layout : Layout Plane T.X := Layout.pi (fun i => Layout.atom (T.site i) _)

def weight (g : Plane) : ℝ :=
  ∑ i, if T.pivot g i then bits (T.D i) * ⟪T.site i, g⟫ else 0

def w : ℝ := (∫ t, T.weight (dir t) ∂turn) / 2

end Tile

/-- Modular inequality (including mod-two), also integrability and width formula. -/
structure ModularLaw : Prop where
  modular (T : Tile) : Modular T.layout T.sites T.Y T.w
  generic (S : Finset Plane) :
    ∀ᵐ t ∂turn, Set.InjOn (fun x => ⟪x, dir t⟫) (S : Set Plane)
  integrable (T : Tile) : Integrable (fun t => T.weight (dir t)) turn
  width (S : Finset Plane) (h : S.Nonempty) :
    let f := fun t => S.sup' h (fun x => ⟪x, dir t⟫)
    Integrable f turn ∧ Δ S = (∫ t, f t ∂turn) / 2

end OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow
