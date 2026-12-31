module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pressure

/-!
# A displacement between two bands

Both bands, chosen rankings and shot. Convenient notation for forward
transmissions. The shot starts on the left; can also use with reversed
roles by flipping all the data.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse

/-- A shot with its endpoints. -/
structure Lane where
  s : Side
  b : Band
  t : Side
  c : Band
  d : Shot

namespace Lane
section
variable (u : Lane)

def flip : Lane := ⟨u.t, u.c, u.s, u.b, u.d.flip⟩

variable (L : Mill)

/-- Geometry and validity. -/
structure Legal : Prop where
  start : u.d.start = u.s
  opp : u.t = u.s.flip
  valid : u.d.Valid L.K
  width : u.b.w = u.c.w

structure Aligned : Prop extends u.Legal L where
  plus : (L.K.frob u.d.p)^u.d.j ∈ L.D.H

def error : ℝ := |Band.gap u.s u.b u.c - delay u.d| / u.b.w

abbrev X := u.b.shape L.D u.s
abbrev Y := u.c.shape L.D u.t
abbrev Z := (L.F.lens u.d (u.X L) (u.Y L)).screen
abbrev area := u.d.area (u.X L) (u.Y L)
abbrev den := Band.singleDen L.D u.d u.b u.c
abbrev left := L.F.left u.d (u.X L) (u.Y L)
abbrev right := L.F.right u.d (u.X L) (u.Y L)
abbrev lhs := (u.left L).comp (L.atBand u.s u.b)
abbrev rhs := (u.right L).comp (L.atBand u.t u.c)

end

end Lane

def forward (b c : Band) (d : Shot) : Lane := ⟨.low, b, .high, c, d⟩

variable [Scope] [Clock] (L : ∀ [Tick], Mill) (u : ∀ [Tick], Lane)

/-- A station shot. Prices and powers will be related to the nominal
area; `precision` ensures errors small even with rate-sized flags. -/
structure Ferry : Prop where
  works : Often L.Works
  b : Bench L u.s u.b
  c : Bench L u.t u.c
  aligned : Often (u.Aligned L)
  precision : Negligible rate (glim u.error)

/-- Exactly aligned station, so no edge losses. -/
structure Lock : Prop extends Ferry L u where
  exact : Often (Band.gap u.s u.b u.c = delay u.d)

/-! ### Fourth shot relay -/

/-- Arrangement to relay the recipe along an exact shot.
Recipe disjoint both ends, same side as **right**, small nominal
mass vs right; response therefore sortable through the right end.
Tank expense small vs nominal area. -/
structure Tow {A : ∀ [Tick], Alphabet} (r : ∀ [Tick], Recipe L A) : Prop where
  side : (fun [Tick] => r.side) = (fun [Tick] => u.t)
  apart : Often (∀ i, Disjoint (r.band i).times u.c.times)
  apart' : Often (∀ i, Disjoint (r.band i).times u.b.times)
  small : Negligible fuel (glim (r.mass / u.c.m))
  tank : Negligible fuel (glim (r.tank u.c / u.den L))


/-! ### Nominal area

Even with partial overlap of time bands, flag transmissions have
a uniform metric bound after scaling to the nominal area.
-/

section
omit [Scope] [Clock]
-- no clocks
def Lane.mag (u : Lane) (L : Mill) : ℝ :=
  Real.sqrt (u.area L / u.den L)

def Lane.specL (u : Lane) (L : Mill) {A : Alphabet}
    (x : (L.slot u.s u.b).Flag A) : (u.Z L).Flag A :=
  ((u.left L).flag x).scale (u.mag L)

def Lane.specR (u : Lane) (L : Mill) {A : Alphabet}
    (y : (L.slot u.t u.c).Flag A) : (u.Z L).Flag A :=
  ((u.right L).flag y).scale (u.mag L)
end

structure Leg : Prop where
  works : Often L.Works
  b : Bench L u.s u.b
  c : Bench L u.t u.c
  legal : Often (u.Legal L)

/-- Strongly funded for left transmission, by nominal area. -/
structure Vast : Prop extends Leg L u where
  funds : Negligible fuel (glim (u.b.vol u.s / u.den L))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
