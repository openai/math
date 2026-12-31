module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Reel

/-!
# Two brushes and fees

Prescribed gates for the mixed-meter test. Shape part, not depending on
any site or presentation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Reel

variable {Leg : Type} {c : ClockData Leg} (R : Reel c)

/-- One lower triangular shear per packet.
Intended to act on the left, as in the play calculus. -/
abbrev Brush := (b : R.Packet) → Matrix (R.Row b) (R.Row b) ℚ

/-- One (possibly signed) temperature per slot. -/
abbrev Temp := R.Slot → ℝ

/-- A slate is a temperature probe and a reading, both in physical
units. Reading is **relative** to zero-shear calibration
(i.e. with thermal and geometric row baseline removed). -/
structure Slate where
  t : R.Temp
  ell : ℝ

/-- Early and late brush, and slates. Use no colors for a
basic (unmasked) test, so only a single brush and slate. -/
structure Plan (g : R.Groups) where
  early : R.Brush
  late : R.Brush
  root : R.Slate
  coat : g.Color → R.Slate

variable {R} {g : R.Groups}

def Plan.full (P : R.Plan g) : R.Brush := P.late * P.early

def monoPlan (B : R.Brush) (d : R.Slate) : R.Plan R.plain where
  early := 1
  late := B
  root := d
  coat := Empty.elim

/-- Only feed into a strictly higher level. -/
structure Flow (L : R.Levels) (B : R.Brush) : Prop where
  diagonal (b i) : B b i i = 1
  step {b i j} (hne : i ≠ j) (h : B b i j ≠ 0) : L ⟨b,j⟩ < L ⟨b,i⟩

/-- Allow nonnegative temperatures of order cap s times a given unit u.
No size bound needed for prescribed readings. -/
def Slate.Fits (d : R.Slate) (s u : ℝ) : Prop :=
  ∀ j, 0 ≤ d.t j ∧ d.t j ≤ cap s * u

/-- The early brush may act only within each color. The later brush
is unrestricted, except that it must preserve ties of the color
slates. Each color slate heats that color plus some unmasked rows. -/
structure Plan.Fits (P : R.Plan g) (L : R.Levels) (s u : ℝ) : Prop where
  early : Flow L P.early
  late : Flow L P.late
  root : P.root.Fits s u
  coat : ∀ i, (P.coat i).Fits s u
  inside {b j k} (hne : j ≠ k) (h : P.early b j k ≠ 0) :
    ∃ i, g.group ⟨b,j⟩ = some i ∧ g.group ⟨b,k⟩ = some i
  tied (i) {b j k} (h : P.late b j k ≠ 0) :
    (P.coat i).t ⟨b,j⟩ = (P.coat i).t ⟨b,k⟩
  isolated {i i' j} (hne : i ≠ i') (h : g.group j = some i') :
    (P.coat i).t j = 0

lemma monoPlan_fits {B : R.Brush} {d : R.Slate} {L : R.Levels} {s u : ℝ}
    (h : Flow L B) (hd : d.Fits s u) :
    (monoPlan B d).Fits L s u := by
  refine ⟨⟨?_, ?_⟩, h, hd, (fun i => Empty.elim i), ?_,
    (fun i => Empty.elim i), fun {i} => Empty.elim i⟩ <;>
    simp +contextual [monoPlan]

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Reel
