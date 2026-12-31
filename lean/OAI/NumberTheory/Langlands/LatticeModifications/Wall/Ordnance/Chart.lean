module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dial.Seat
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shelf.Stamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Measurement
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

/-! # Rig chart books and their comparisons

For an actual comparison we can relate palettes by a good counter
map respecting all the classical measurements indicated by a
relation (which in particular specifies which measurements play
against which on the two sides).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

open AG

variable {R : Roster} {S : Shape R} (A : Ordnance S)

/-- Pilot test (raw). -/
structure Call where
  F : FieldOver R.toGround
  t : unitBall F.K
  p : Pilot S F
  d : A.D.Stone

def Call.Available {A : Ordnance S} (c : A.Call) : Prop :=
  c.t ≠ 0 ∧ ‖c.t‖ < 1

def Call.run {A : Ordnance S} (c : A.Call) (X : A.Rig) : VDivR X.farm.param →ₗ[ℝ] ℝ :=
  X.M.measure X.r c.t c.p c.d

structure ChartBook (σ : Type) where
  ok : A.Rig → Prop
  price : (X : A.Rig) → (σ → ℝ) →ₗ[ℝ] EPicR X.farm.special.gd

variable {A} {σ τ : Type}

def alcove (A : Ordnance S) (d : Dial S σ) : A.ChartBook σ where
  ok _ := True
  price X := d.price X.farm.special

namespace ChartBook

def q (b : A.ChartBook σ) (X : A.Rig) : Counter S σ :=
  ⟨X.O,X.farm,b.price X⟩

variable {R' : Roster} {T : Shape R'} {B : Ordnance T}
variable (b : A.ChartBook σ) (e : B.ChartBook τ) [Finite σ]

structure Sync (r : A.Call → B.Call → Prop)
    (g : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) (X Y) (f : (b.q X).Map (e.q Y)) : Prop where
  base : f.base = g
  lit : f.Lit
  run {c d} : c.Available → d.Available → r c d →
    ∀ D, d.run Y (f.fee D) = c.run X D

def shelf : Shelf S σ where
  X := A.Rig
  q := b.q
  ok := b.ok
  move {X Y} := b.Sync b Eq LinearMap.id X Y

/-- Price sheet uses all eligible scripts on active entries. -/
abbrev Stamp := b.shelf.Stamp

abbrev Compared [Finite τ] (r : A.Call → B.Call → Prop)
    (g : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) (x : ℂ)
    (μ : b.Stamp) (ν : e.Stamp) : Prop :=
  μ.Compare (B := e.shelf) (b.Sync e r g) x ν

end ChartBook
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
