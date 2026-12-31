module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Bulletin
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Prismatic

/-!
# Normalization and horizontal widths

Volume in wage polynomial form (using block volumes, their products),
and the raw widths used in model pricing in mixed coordinates.
(See `Laws`.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

namespace Piece

variable (w)

def sigma : ℝ := ∏ b, (w.word b).s.sigma (w.badges b)

def volume : ℝ := ∏ b, (w.word b).volume

lemma sigma_pos : 0 < w.sigma :=
  Finset.prod_pos fun b _ => (w.word b).s.sigma_pos _

lemma volume_pos : 0 < w.volume :=
  Finset.prod_pos fun b _ => (w.word b).volume_pos

def palette (b : w.B) : (w.rise b).Palette :=
  (w.rise b).split fun i => (w.word b).pigment i

/-- In panel coordinates for the orientation `s`, widths from chips of a fixed side. -/
def half (s : w.Face) (side : Bool) : (w.shape s).Panel → ℝ :=
  w.panels s fun b => (w.rise b).width (s b) (w.palette b side)

abbrev left := w.half w.base false
abbrev right := w.half w.base true

def total (s : w.Face) : (w.shape s).Panel → ℝ :=
  w.panels s fun b => (w.rise b).width (s b) ((w.rise b).sumPair (w.palette b))

lemma total_eq (s : w.Face) : w.total s = w.half s false + w.half s true :=
  rfl

end Piece
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
