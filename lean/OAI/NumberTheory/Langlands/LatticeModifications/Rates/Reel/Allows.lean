module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Paint
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Reel.Bids

/-!
# Relative bills of a reel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Reel

variable {Leg : Type} {c : ClockData Leg}
variable (R : Reel c) (h : Chassis c) (p : Nat.Primes)

/-- Slot trajectories. Already recut. -/
abbrev Film := (j : R.Slot) → Traj p (R.Ax h j.1)

/-- Sheets at slots. -/
abbrev Paint := (j : R.Slot) → Sheet p (R.Ax h j.1)

/-- Site-independent reference. -/
abbrev Swatch := (b : R.Packet) → Sheet.Swatch (R.Row b) (R.Ax h b)

/-- Arch references for the plan. -/
structure Swatches where
  early : R.Swatch h
  late : R.Swatch h

variable {R h p} {g : R.Groups}

namespace Paint

variable (x : R.Paint h p)

abbrev packet (b : R.Packet) (j : R.Row b) := x ⟨b,j⟩

def Valid (s D : ℝ) (T : R.Film h p) : Prop :=
  ∀ j, (x j).Valid s D (T j)

def Ready (s : ℝ) (B : R.Brush) (F : R.Swatch h) : Prop :=
  ∀ b, Sheet.Ready (x.packet b) s (B b) (F b)

def bill (m : Micro) (B : R.Brush) (t : R.Temp) : ℝ :=
  ∑ b, R.wt m b * Sheet.bill (x.packet b) (B b) (fun j => t ⟨b,j⟩)

/-- Common presentation for both brushes at a site. -/
structure Presents (s u : ℝ) (P : R.Plan g) (F : R.Swatches h) (T : R.Film h p) :
    Prop where
  valid : x.Valid s (depth s u) T
  early : x.Ready s P.early F.early
  late : x.Ready s P.late F.late

end Paint

/-- Low and high fee claim for the film. Vacuous options 0 and window width.
For other claims present a mixed bill. -/
structure Plan.Allows (P : R.Plan g) (m : Micro) (s u H : ℝ) (F : R.Swatches h)
    (T : R.Film h p) (l h' : ℝ) : Prop where
  low : l ≤ 0 ∨ ∃ x : R.Paint h p, x.Presents s u P F T ∧ P.Bid s u (x.bill m P.full) l
  high : H ≤ h' ∨ ∃ x : R.Paint h p, x.Presents s u P F T ∧ P.Lift s u (x.bill m P.full) h'

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Reel
