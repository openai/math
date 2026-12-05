module
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OAI

/-!
# Local corner sector labels

The estimates use only sector coordinates (positive quadrant), side decorations,
and the developed linear coordinates supplied by the topology.
-/

@[expose] public section
namespace Yamabe.Surgery.ToricCorner

/-- Depth class for interpolation along a sector ray. -/
inductive PitchClass
| deep | ordinary | special
deriving DecidableEq

inductive Bend
| neg | zero | pos
deriving DecidableEq

def Bend.int : Bend → ℤ
| neg => -1
| zero => 0
| pos => 1

def Bend.d : Bend → ℝ
| neg => -1
| zero => 0
| pos => 1

noncomputable def Bend.scale (b : Bend) : ℝ := 1 / (1 - b.d/2)

/-- Source sector accommodates the metric angular shear. -/
structure Seam where
  bend : Bend
  source : Bool
deriving DecidableEq

def Seam.rev (s : Seam) : Seam := ⟨s.bend, !s.source⟩

def Seam.amt (s : Seam) : ℝ := if s.source then s.bend.d else 0

structure Ray where
  seam : Seam
  pace : PitchClass
deriving DecidableEq

def Ray.rev (r : Ray) : Ray := ⟨r.seam.rev,r.pace⟩

def Ray.Valid (r : Ray) : Prop := r.pace = .special → r.seam.bend = .zero
deriving Decidable

/-- Label on one quadrant. x-ray means pinning in x, i.e. ray x=0.

`frame` maps quadrant column momenta into the global developed plane at
a non-exceptional corner only (give any frame if `exc`).
-/
structure Sector where
  x : Ray
  y : Ray
  frame : Matrix (Fin 2) (Fin 2) ℤ
  exceptional : Bool := false

/-- The transition across x=0 to the adjacent quadrant, in corresponding
coordinate order (pin x, transverse y). -/
def Bend.crossZ (b : Bend) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![-1, 0; b.int, 1]

def Bend.cross (b : Bend) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1, 0; b.d, 1]

def switchZ : Matrix (Fin 2) (Fin 2) ℤ := !![0,1;1,0]

def switch : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]

def Sector.swap (s : Sector) : Sector := ⟨s.y,s.x,s.frame * switchZ,s.exceptional⟩

noncomputable def Sector.basis (s : Sector) : Matrix (Fin 2) (Fin 2) ℝ :=
  .of fun i j => s.frame i j

structure Sector.Valid (s : Sector) : Prop where
  x : s.x.Valid
  y : s.y.Valid
  deep_x_of_special_y : s.y.pace = .special → s.x.pace = .deep
  deep_y_of_special_x : s.x.pace = .special → s.y.pace = .deep
  exceptionalX : s.exceptional = true → s.x.seam.bend = .zero ∧ s.x.pace = .ordinary
  exceptionalY : s.exceptional = true → s.y.seam.bend = .zero ∧ s.y.pace = .ordinary
  small : ∀ i j, |s.frame i j| ≤ 3
  det : |s.frame 0 0 * s.frame 1 1 - s.frame 0 1 * s.frame 1 0| = 1

structure Sector.Match (s t : Sector) : Prop where
  ray : t.x = s.x.rev
  frame : t.frame * s.x.seam.bend.crossZ = s.frame

structure Sector.Fits (s t : Sector) : Prop where
  ray : t.x = s.x.rev
  exceptional : t.exceptional = s.exceptional
  frame : s.exceptional = false → t.frame * s.x.seam.bend.crossZ = s.frame

end Yamabe.Surgery.ToricCorner

end

end OAI
