module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink

/-!
# Masking and heating installation (layout)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

variable {Leg : Type} {c : ClockData Leg} {m : Micro}
variable {K : LabelKit} (A : RateAtlas K) (h : Chassis c)

namespace Stock

variable [Fintype Leg] (w : Stock m)

def leafLab (l : w.Leaf) : Lab K :=
  h.leafLab A (w.chip l) m (some (w.worker l))

/-- Original worker stock register. -/
def lab : Lab K :=
  .pack (w.leafLab A h)

def parts : Lab.Parts (w.lab A h) (w.leafLab A h) :=
  .pack _

end Stock

/-- A job to run with the given hardware at pricing scale s. -/
structure Setup {Leg : Type} {c : ClockData Leg} {K : LabelKit}
    (_A : RateAtlas K) (_t : Tuner) (_h : Chassis c) (_s : ℝ) where
  m : Micro
  w : Stock m
  R : Reel c
  hire : Hire w R
  level : R.Levels
  g : R.Groups

variable {A h} {t : Tuner} {s : ℝ}

namespace Setup

variable (f : Setup A t h s)

/-- Assembly-size requirements. -/
structure Fits [Fintype Leg] : Prop where
  size : f.R.Fit f.m s f.level f.g
  leaves : Fintype.card f.w.Leaf ≤ f.m.lg ^ 10
  hire : f.hire.Fits

/-- Coarse label, replicated at the allocated rate. -/
abbrev letter (j : f.R.Slot) : Lab K :=
  A (f.R.rate j.1) (Ink.label t (f.R.Ax h j.1) s)

abbrev msg (j : f.R.Slot) :=
  Ink.msg t (f.R.Ax h j.1) s (f.level j)

/-- Coarse letters of a color (also of the unmasked rows). -/
def bank (i : Option f.g.Color) : Lab K :=
  .pack (fun j : f.g.Part i => f.letter j.val)

def letters (i : Option f.g.Color) :
    Lab.Parts (f.bank i) (fun j : f.g.Part i => f.letter j.val) :=
  .pack _

/-- Working register. -/
def work : Lab K :=
  .pack f.bank

def banks : Lab.Parts f.work f.bank :=
  .pack _

/-- General output register. -/
abbrev out (Pad Rest : Lab K) : Lab K :=
  (f.work.prod Pad).prod Rest

variable [Fintype Leg]

/-- Whole register. -/
abbrev lab : Lab K := f.w.lab A h

/-- Installation common through changes of geometry.
All parameters in local fee units. -/
structure Cafe where
  Pad : Lab K
  Rest : Lab K
  gate : Lab.Gate f.lab (f.out Pad Rest)
  padCoeff : ℝ
  workCoeff : ℝ
  lo : ℝ
  hi : ℝ

variable {f}

abbrev Cafe.out (q : f.Cafe) : Lab K := f.out q.Pad q.Rest

/-- Heater cut: function of working-register score and pad score. -/
def Cafe.keep (q : f.Cafe) : Set (ℝ × ℝ) :=
  {x | q.workCoeff * x.1 + q.padCoeff * x.2 ∈ Set.Icc q.lo q.hi}

end Setup

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
