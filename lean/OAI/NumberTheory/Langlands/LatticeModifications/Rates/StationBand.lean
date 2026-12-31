module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.BankTest
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Cafe
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Reel.Allows
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink.InkZoom
public import OAI.NumberTheory.Langlands.WaveChoir

/-!
# Working registers for pricing

The *band* has one slot per hire. In raw pricing (e.g. far sparse
probe tests) this is the actual immutable slot. In heated pricing
this is an effective coarser slot.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates
open EN Compression

variable {Leg : Type} {c : ClockData Leg} {m : Micro}
  {K : LabelKit} {A : RateAtlas K}

/-- Working messages. Zoom selects how to straighten. -/
structure Band (h : Chassis c) (R : Reel c) where
  zoom : Micro
  label : R.Slot → Lab finiteKit
  msg : (j : R.Slot) → Msg (R.Ax h j.1) Unit (label j)

def Hire.raw {w : Stock m} {R : Reel c} (k : Hire w R) (t : Tuner) (h : Chassis c) :
    Band h R where
  zoom := m
  label _ := m.msgLab
  msg j := h.msg t m (some (w.worker (k.leaf j))) (k.row j)

variable {h : Chassis c} {t : Tuner} {s : ℝ}

def Setup.band (f : Setup A t h s) : Band h f.R where
  zoom := Ink.zoom s
  label j := Ink.label t (f.R.Ax h j.1) s
  msg := f.msg

namespace Band

variable {R : Reel c} (b : Band h R)
section
variable (A : RateAtlas K)

/-- Physical slots. -/
abbrev letter (j : R.Slot) : Lab K :=
  A (R.rate j.1) (b.label j)

/-- Register by color. For `Setup.band` defeq to `Setup.bank`. -/
def bank (g : R.Groups) (i : Option g.Color) : Lab K :=
  .pack (fun j : g.Part i => b.letter A j.val)

def letters (g : R.Groups) (i : Option g.Color) :
    Lab.Parts (b.bank A g i) (fun j : g.Part i => b.letter A j.val) :=
  .pack _

end

variable {p : Nat.Primes} {G : Geo K} (Q : Choir A G p)

/-- Straightened echo per slot. -/
def note (j : R.Slot) (x : Traj p (R.Ax h j.1)) : Echo G (b.letter A j) :=
  (Q.sing b.zoom (b.msg j) x).take _

/-- Echo of a film on each bank. -/
def echo (g : R.Groups) (T : R.Film h p) (i : Option g.Color) :
    Echo G (b.bank A g i) :=
  .pi (b.letters A g i) (fun j => b.note Q j (T j))

/-- Nominal echo energy. -/
def energy (_Q : Choir A G p) (m : Micro) (g : R.Groups) (i : Option g.Color) : ℝ :=
  ∑ j : g.Part i, R.wt m j.val.1 * (b.msg j).disp (G.pull (A 1)) 1

/-- A pricing test for each bank. -/
abbrev Tests (_Q : Choir A G p) (g : R.Groups) :=
  ∀ i, BankTest G (b.bank A g i)

abbrev TestsFit (m : Micro) (B u : ℝ) {g : R.Groups} (v : b.Tests Q g) :=
  ∀ i, (v i).Fits m B u (b.energy Q m g i)

abbrev Fees (m : Micro) (B u H : ℝ) {g : R.Groups} (v : b.Tests Q g)
    (T : R.Film h p) (l h' : ℝ) :=
  BankFees m B u H v (b.energy Q m g) (b.echo Q g T) l h'

end Band
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
