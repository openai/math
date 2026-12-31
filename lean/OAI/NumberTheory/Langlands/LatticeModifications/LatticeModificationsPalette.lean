module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ramp
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Star.StarDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Defs

/-!
# Palettes

Unary travel in clock space (Papers 4,5). Palette = ramp with the ultrafilter
remembered (so compatible extension is a preorder). The domain of travel at
one slot will require such a palette to contain a star. Thus within this
domain **all** palettes span and have the interior-neighbor property in
their geometry.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Filter

variable {Leg I J : Type} {c : ClockData Leg} {u : UFrame I} {v : UFrame J}

/-- A ramp in a given frame. -/
@[ext] structure Palette (c : ClockData Leg) (u : UFrame I) extends Ramp c I

/-- Treat a ramp as a palette in a particular ultrafilter. -/
abbrev Ramp.palette (x : Ramp c I) (u : UFrame I) : Palette c u := ⟨x⟩

instance : Travel.Canvas (Palette c u) := ⟨fun p => p.shape⟩

instance : Preorder (Palette c u) where
  le x y := Ramp.LE u.f x.toRamp y.toRamp
  le_refl _ := Ramp.LE.refl
  le_trans _ _ _ := Ramp.LE.trans

namespace Ramp

/-- Union ramp, preferring the left-hand palette at common names. -/
def patch (x y : Ramp c I) : Ramp c I where
  shape := x.shape ∪ y.shape
  colors i a := if a ∈ x.shape then x.colors i a else y.colors i a

end Ramp

variable [Fintype Leg]

/-- Standard unary star ramp. -/
def ClockData.Star.ramp (s : c.Star) (slot : ℕ) (t : I → c.Color) : Ramp c I where
  shape := s.face slot
  colors i a := s.nameColor (t i) a.2

abbrev ClockData.Star.palette (s : c.Star) (u : UFrame I) (slot : ℕ) (t : I → c.Color) :
    Palette c u :=
  (s.ramp slot t).palette u

namespace Ramp

/-- The palette contains a star at a slot. -/
def Stars (x : Ramp c I) (u : UFrame I) (slot : ℕ) : Prop :=
  ∃ (s : c.Star) (t : I → c.Color), LE u.f (s.ramp slot t) x

/-- Good for unary travel with color criterion `P`. -/
structure Pal (x : Ramp c I) (u : UFrame I) (slot : ℕ) (P : (I → c.Color) → Prop) : Prop where
  slots : x.shape.slots = {slot}
  stars : x.Stars u slot
  all : x.All P

end Ramp

namespace Palette

abbrev patch (x y : Palette c u) : Palette c u := (x.toRamp.patch y.toRamp).palette u

abbrev reindex (x : Palette c u) (v : UFrame J) (f : J → I) : Palette c v :=
  (x.toRamp.reindex f).palette v

abbrev shift (x : Palette c u) (r : I → Leg → ℝ) : Palette c u :=
  (x.toRamp.shift r).palette u

abbrev Stars (x : Palette c u) (slot : ℕ) := x.toRamp.Stars u slot

abbrev Pal (x : Palette c u) (slot : ℕ) (P : (I → c.Color) → Prop) := x.toRamp.Pal u slot P

end Palette

end OAI.NumberTheory.Langlands.LatticeModifications
