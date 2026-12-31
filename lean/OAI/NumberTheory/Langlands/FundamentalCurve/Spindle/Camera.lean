module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Furnace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Drift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Cloud
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Scroll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.DrumWord
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Drum.DrumCol

/-!
# One negative with fitted grading
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

variable {I : Type}

/-- Base data between stopping and UL. This is a unit-size cloud with
a coherent grading. Carries background furnace for pinning. -/
structure Camera (U : UFrame I) (Λ : Type) (H : S.Horizons) where
  X : I → C
  r : Negative S X Λ
  τ : BaseToll Λ
  band : ∀ i, (r.tray i).Band
  g : ∀ i, Fin (r.tray i).n → Triple
  Y : I → C
  G : ∀ i, Grading (X i) (Y i) (Fin (r.tray i).n)
  unit (i) : len C (X i) = 1
  fair : Fair U r τ band g
  fits (i) : Fits (r.tray i) (G i)
  stove : Furnace H

namespace Camera
variable {U : UFrame I} {Λ : Type} {H : S.Horizons}
variable (a : Camera U Λ H)

abbrev row (i) := a.r.tray i

abbrev base (i) : Drum S (Fin (a.row i).n) (a.X i) (a.Y i) :=
  ⟨(a.row i).s,a.G i,(a.row i).slope⟩

abbrev spool (w) (i) := (a.base i).word w

abbrev drum (w c) (i) := (a.spool w i).col c

def rowScroll (i) : Scroll (a.base i) where
  n := (a.row i).n
  F := (a.row i).F
  k := Equiv.refl _
  lo := (a.fits i).ker
  hi := (a.fits i).dom

def spoolScroll (w) (i) : Scroll (a.spool w i) :=
  match w with
  | .leaf => a.rowScroll i
  | .pair _ _ => .regular _

def dial (w c) (i) : Scroll (a.drum w c i) := .regular _

abbrev spooler (w i) := (a.spoolScroll w i).wrap

abbrev roll (w c i) := (a.dial w c i).wrap

abbrev send {w} (d : Drift M I w) (x : w.channel → ℝ) (i : I) :
    M.Probe (a.spool w i).s.slot :=
  signal (a.row i) (a.band i) w (d.probe i x)

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
