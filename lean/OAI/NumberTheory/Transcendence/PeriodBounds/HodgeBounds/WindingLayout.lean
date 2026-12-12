module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SectorCoordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.BandLayout
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.MatrixGates
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.TestBlocks


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Equiv

variable [Digit] {V : Chapel} {I : Type}

/-- One layout, including Puiseux coordinates. -/
structure WindingLayout (b : TestBlocks V) (a : Hour V I) where
  X : Type
  Y : Type
  C : Type
  [xadd : AddCommGroup X]
  [yadd : AddCommGroup Y]
  [cadd : AddCommGroup C]
  [xalpha : Alphabet X]
  [yalpha : Alphabet Y]
  [calpha : Alphabet C]
  K : Region
  rack : Rack b.rank K X Y C
  grip (j : b.B) : a.SectorChart (b.key j) K.len

namespace WindingLayout
attribute [instance] xadd yadd cadd xalpha yalpha calpha

variable {b : TestBlocks V} {a : Hour V I} {i : I} (L : WindingLayout b a)

abbrev single (j : V.J) (K : Region) (g : a.SectorChart j K.len) : WindingLayout (V.oneBlock j) a where
  X := (V.f j).I × Bool → Word K
  Y := (V.f j).I × Bool → Word K
  C := Unit
  K := K
  rack := duetRack (V.f j).I K
  grip _ := g

abbrev Tag (j : b.B) := b.rank j × Bool → Word L.K
abbrev Gauge (j : b.B) := (b.f j).group L.K.len

def code (p : a.Choice i) (s z : ℂ) (y : ∀ j, (b.f j).P.Y) (j : b.B) : L.Gauge j :=
  (L.grip j).code p s z (y j)

def finger (j : b.B) : L.Gauge j →* Perm (L.Tag j) :=
  DigitWindows.ccontra _

/-- Label permutation: arithmetic to Betti. -/
def relabel (p : a.Choice i) (s z : ℂ) (y : ∀ j, (b.f j).P.Y) : Perm L.X :=
  L.rack.perm (fun j => L.finger j (L.code p s z y j), 1)

lemma relabel_add (p : a.Choice i) (s z : ℂ) (y : ∀ j, (b.f j).P.Y) (x x' : L.X) :
    L.relabel p s z y (x+x') = L.relabel p s z y x + L.relabel p s z y x' :=
  L.rack.perm_add _ (fun j c d =>
    map_add (DigitWindows.ccontraAdd (Word L.K) (L.code p s z y j)) c d)
    (fun _ _ => rfl) _ _

/-- The winding permutation at identity: coordinate change when going around.
That is, inverse *parallel transport* around zero;
for acts-on-roots inertia, this direction reads as positive-turn
*code change*, negative-turn *Galois action on the module*. -/
def winding (cold : Perm L.C) : Perm L.X :=
  L.rack.perm (fun j => L.finger j (L.grip j).wind, cold)

end WindingLayout
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
