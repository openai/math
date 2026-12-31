module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rows

/-!
# Schedule and shape of a price program

Hardware split plan for mixed fee probes (Paper 4, §36).
A packet comprises rows of the same rate and shape, on which
matrix circuits can be run independently. There may be arbitrarily
many packets, e.g. quadrature nodes.

Works with worker stocks of a *single* microscope `m` at a time.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Real

/-! ### Auxiliary resolution schedule

The shape chosen for parameter `s` may be reused at any sufficiently
large microscopic speed. Inequalities below allow generous ranges
around the intended powers of s.
-/

/-- A size beyond any polynomial in s as s → ∞ (if a>0). -/
def pot (s a : ℝ) : ℝ := exp (s ^ a)

lemma pot_pos (s a : ℝ) : 0 < pot s a := exp_pos _

positivity_by pot _ _ using pot_pos

/-- The main size bound (number of slates, total weight, reciprocals
of margins, ...). -/
def cap (s : ℝ) : ℝ := pot s 0.001

lemma cap_pos (s : ℝ) : 0 < cap s := pot_pos ..

positivity_by cap _ using cap_pos

/-- Budget on s for a given microscope (for available spare cells).
Eventually holds at any fixed s>1. -/
structure Budget (m : Micro) (s : ℝ) : Prop where
  one_lt : 1 < s
  avail : s ^ 2 ≤ m.trunc

/-- Relative payment error, faster than any exp(-poly(log M)).
Used also when oscillators and masks are absent. -/
def super (m : Micro) : ℝ := (pot m.M 0.001)⁻¹

lemma super_pos (m : Micro) : 0 < super m := by unfold super; positivity

positivity_by super _ using super_pos

variable {Leg : Type}

/-- Shape and physical rate. Rows within a packet share a summand and rate. -/
structure Reel (c : ClockData Leg) where
  Packet : Type
  [finPacket : Fintype Packet]
  [decPacket : DecidableEq Packet]
  Row : Packet → Type
  [finRow : ∀ b, Fintype (Row b)]
  [decRow : ∀ b, DecidableEq (Row b)]
  summand : Packet → c.Summand
  rate : Packet → PosReal

attribute [instance] Reel.finPacket Reel.decPacket Reel.finRow Reel.decRow

namespace Reel

variable {c : ClockData Leg} (R : Reel c) (m : Micro)

/-- All slots. -/
abbrev Slot := Σ b : R.Packet, R.Row b

/-- Axes for a packet in a chassis. -/
abbrev Ax (h : Chassis c) (b : R.Packet) := h.Ax (R.summand b)

/-- Width per slot of this packet, **before** clock factor `exp (-recut)`. -/
def wt (b : R.Packet) : ℝ := m.M ^ 2 * R.rate b * m.workerAmp

lemma wt_pos (b : R.Packet) : 0 < R.wt m b := by
  unfold wt
  have := (R.rate b).property
  positivity

positivity_by wt _ _ _ using wt_pos

def total : ℝ := ∑ j : R.Slot, R.wt m j.1

/-- Mask groups: each is an independent factor for the detector filter.
`none` is the unmasked part. -/
structure Groups where
  Color : Type
  [fin : Fintype Color]
  [dec : DecidableEq Color]
  group : R.Slot → Option Color

attribute [instance] Groups.fin Groups.dec

/-- Active slots in a mask factor (or the unmasked part). -/
abbrev Groups.Part {R : Reel c} (g : R.Groups) (i : Option g.Color) :=
  {j : R.Slot // g.group j = i}

def Groups.mass {R : Reel c} (g : R.Groups) (i : Option g.Color) : ℝ :=
  ∑ j : g.Part i, R.wt m j.val.1

/-- No masks. -/
def plain : R.Groups where
  Color := Empty
  group _ := none

/-- Chooses recoding width/blur level for every active slot. -/
abbrev Levels := R.Slot → ℕ

/-- Size constraints for price and coverage theorems. -/
structure Fit (s : ℝ) (level : R.Levels) (g : R.Groups) : Prop where
  budget : Budget m s
  card_row : ∀ b, Fintype.card (R.Row b) ≤ cap s
  total : R.total m ≤ cap s
  level_bound : ∀ j, level j ≤ s ^ (0.25 : ℝ)
  colors : Fintype.card g.Color ≤ cap s
  mass : ∀ i : g.Color, (cap s)⁻¹ ≤ g.mass m (some i)

end Reel

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
