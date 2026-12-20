/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Basic
public import OAI.NumberTheory.RankCircuits.MW.Tango.Market
public import OAI.NumberTheory.RankCircuits.NSA.StdPart

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Square Cabinet Tango
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Spectral axes and a set of colors. -/
structure Palette (R : Rotor C S) (ι : Type) [Fintype ι] where
  x : ι → C.Loop
  y : ι → Ink
  ρ : ℝ
  nonneg : 0 ≤ ρ
  seed (i) : Seed C.E (y i)
  gram (a : ι → ℤ) : HasSt (R.q (∑ i, a i • y i)) (ρ * ∑ i, (a i : ℝ)^2)

namespace Palette
variable (P : Palette R ι)


scoped instance : CommMonoid C.Line where
  mul_assoc := by standardize; exact mul_assoc
  one_mul := by standardize; exact one_mul
  mul_one := by standardize; exact mul_one
  mul_comm := by standardize; exact mul_comm

/-- Full mark of the palette. -/
def mark := ∏ i, C.lamp (P.x i) (P.y i)

/-- Simple poles include auxiliaries. -/
def loop : Pole ι → C.Loop
  | .single i => P.x i
  | .plus i j _ => P.x i + P.x j
  | .minus i j _ => P.x i - P.x j

/-- Both pulses are finite for each basic axis. -/
def Mild (F : S.V.Flag) : Prop := ∀ i b, R.pulse (P.x i) b F ≼ 1

/-- Both pulses are finite for each pole. -/
def Smooth (F : S.V.Flag) : Prop := ∀ L b, R.pulse (P.loop L) b F ≼ 1
