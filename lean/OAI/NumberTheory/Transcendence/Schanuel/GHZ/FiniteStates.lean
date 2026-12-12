module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Walsh
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Volume

/-!
# Scenes at the finite level

Generator templates with assigned normalization and exact-pricing
certificates. Here, locations are in physical units (temperatures
times eps).

For mask-based convexity the interface is a Patch (affine locations
and scores), costing exactly zero cold volume after normalization,
which can be generated locally from signed GHZ states up to auxiliary
unit-normalized resources on the thermal wall.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Tensor Tensor.Flat Matrix

variable {X Y : Type}

/-- Finite generator + single score (in nats). -/
structure Tile (X : Type) where
  gen : Gen X
  pay : ℝ

namespace Tile

variable (t : Tile X) (u : Tile Y)

@[implicit_reducible]
def prod : Tile (X × Y) :=
  ⟨t.gen.prod u.gen, t.pay + u.pay⟩

@[implicit_reducible]
def rows (e : Y ≃ X) : Tile Y :=
  ⟨t.gen.rows _ e.injective, t.pay⟩

@[implicit_reducible]
def push [Fintype X] (M : Matrix Y X ℂ) (h : Surj M) : Tile Y :=
  ⟨t.gen.push M h, t.pay⟩

@[implicit_reducible]
def wing [Fintype X] (c : Config X) : Tile X :=
  t.push c.walsh (by
    classical
    intro v
    exact ⟨_, (mulVec_mulVec v c.walsh c.walsh).trans (by simp)⟩)

@[implicit_reducible]
def shift (s : ℝ) : Tile X := ⟨t.gen, t.pay + s⟩

/-- Readonly radius shorthand. -/
def rad : ℝ := t.gen.portLayout.rad

variable (X) [Fintype X] [Nonempty X]

@[implicit_reducible]
def wire (y : ℝ) : Tile X :=
  ⟨.wire y X, 0⟩

open Classical in
@[implicit_reducible]
def showGen (m : PortLayout) (f : X → m.port) (hf : Function.Injective f) : Gen X where
  portLayout := m
  mat := Matrix.of fun x p => if p = f x then 1 else 0
  surj v := ⟨Function.extend f v 0, by
    ext x; simp [mulVec, dotProduct, hf.extend_apply]⟩

omit [Fintype X] [Nonempty X] in
theorem showGen_mat (m : PortLayout) (f : X → m.port) (hf : Function.Injective f)
    [DecidableEq m.port] (x : X) (p : m.port) :
    (showGen X m f hf).mat x p = if p = f x then 1 else 0 := by
  simp [showGen]

/-- Normalized tile for `a ≤ b`. -/
@[implicit_reducible]
def curtain (a b : ℝ) : Tile X where
  gen := showGen X ((PortLayout.atom a X).prod (PortLayout.atom b X))
    (fun x => (x,x)) (fun _ _ h => congrArg Prod.fst h)
  pay := -((b - a) / 2 * Real.log (Fintype.card X))

theorem curtain_mat [DecidableEq X] (a b : ℝ) (x : X) (p : X × X) :
    (curtain X a b).gen.mat x p = if p = (x,x) then 1 else 0 := by
  simp [curtain, showGen]

variable {X}

/-- Plane coordinate, including backwards intervals. -/
def signed (c : Config X) (a b : ℝ) : Tile X :=
  if a ≤ b then curtain X a b else (curtain X b a).wing c

/-- Triple-crossing chart on the side u≤v (and a≤b). -/
@[implicit_reducible]
def west (c : Config X) (a b u v : ℝ) : Tile (X × X) :=
  (signed c a u).prod (signed c b v)

/-- Triple-crossing chart on the side v≤u (and a≤b). -/
@[implicit_reducible]
def east (c : Config X) (a b u v : ℝ) : Tile (X × X) :=
  ((signed c a v).prod (signed c b u)).rows c.shear

end Tile

/-- Segment endpoints for physical locations and scores. -/
abbrev Legs := ℝ × ℝ

def mix (s : ℝ) (x : Legs) : ℝ := (1-s) * x.1 + s * x.2

/-- A family for interpolation of normalized tiles. -/
structure Patch (X : Type) where
  port : Type
  [fintype : Fintype port]
  [nonempty : Nonempty port]
  net : Layout Legs port
  mat : Matrix X port ℂ
  surj : Surj mat
  pay : Legs

attribute [instance] Patch.fintype Patch.nonempty

@[implicit_reducible]
def Patch.tile (p : Patch X) (s : ℝ) : Tile X :=
  ⟨⟨{port := p.port, net := p.net.map (mix s)}, p.mat, p.surj⟩, mix s p.pay⟩

namespace Tile
open Filter Topology

/-- Profile-correct price in the far hub limit. -/
def Balanced [Fintype X] (t : Tile X) (v : Profile) : Prop :=
  ∀ s : Side, Tendsto (fun h =>
    (Real.log (v.ρ (t.gen.portLayout.scene (s.hub h) X) (ThermalPrice.vec t.gen.mat)) -
      h * Real.log (Fintype.card X)) + t.pay) atTop (𝓝 0)

/-- Rational up to a unit phase. -/
def Uniform (t : Tile X) : Prop :=
  ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x p, σ (t.gen.mat x p) = z * t.gen.mat x p

/-- `p` can be made from `t` by right-multiplying its matrix by a free
transformation (e.g. local). -/
def Made (p t : Tile X) : Prop :=
  p.pay = t.pay ∧
  ∃ E : Matrix t.gen.portLayout.port p.gen.portLayout.port ℂ,
    TP (t.gen.portLayout.bank.prod p.gen.portLayout.bank) (ThermalPrice.vec E) 0 ∧
    t.gen.mat * E = p.gen.mat

/-- Unit-sized auxiliary input beside a tile. -/
@[implicit_reducible]
def beside (t : Tile X) (u : Tile Unit) : Tile X :=
  (t.prod u).rows (Equiv.prodPUnit X).symm

/-- A proxy for `t`, of equal normalized cost zero (on the nose,
before eps tends to zero). The needed resources and transformation
are included. -/
structure Covers [Fintype X] (v : Profile) (R : ℝ) (p t : Tile X) : Prop where
  tight : p.Balanced v
  uniform : p.Uniform
  rad : p.rad ≤ R
  made : ∃ u : Tile Unit, u.Balanced v ∧ u.Uniform ∧ u.rad ≤ R ∧ p.Made (t.beside u)

end Tile

def BoundedLegs (R : ℝ) (x : Legs) : Prop :=
  |x.1| ≤ R ∧ |x.2| ≤ R

/-- Interface for mask constructions. Bounded coordinates, physical units.
The east and west charts use the *same* patch, even at ties. -/
structure RotationTree (v : Profile) : Prop where
  signed {X : Type} [Fintype X] [Nonempty X] (c : Config X)
    {R} {a b} (ha : BoundedLegs R a) (hb : BoundedLegs R b) :
    ∃ p : Patch X, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tile.Covers v R (p.tile s) (Tile.signed c (mix s a) (mix s b))

  across {X : Type} [Fintype X] [Nonempty X] (c : Config X)
    {R} {a b x y} (ha : BoundedLegs R a) (hb : BoundedLegs R b)
    (hx : BoundedLegs R x) (hy : BoundedLegs R y)
    (hab : a ≤ b) :
    ∃ p : Patch (X × X), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (mix s x ≤ mix s y →
        Tile.Covers v R (p.tile s) (Tile.west c (mix s a) (mix s b) (mix s x) (mix s y))) ∧
      (mix s y ≤ mix s x →
        Tile.Covers v R (p.tile s) (Tile.east c (mix s a) (mix s b) (mix s x) (mix s y)))

end GHZ
