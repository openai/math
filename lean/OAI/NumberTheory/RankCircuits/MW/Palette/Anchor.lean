/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Palette.Basic
public import OAI.NumberTheory.RankCircuits.MW.Rotor.Interface
public import OAI.NumberTheory.RankCircuits.SQ.RawPts
public import OAI.NumberTheory.RankCircuits.Assembly.Capped

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Palette

open NSA Growth HX HX.Obj Square Cabinet Tango
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S} {ι : Type} [Fintype ι] [DecidableEq ι]
  (P : Palette R ι)

open Rotor Assembly

/-- Observers common to the palette axes. -/
def Watch (d : S.V.End) := ∀ i, Observer S (P.x i) d

/-- Input for high-accuracy insertion. -/
structure Anchor (c : ℝˢ) (F : S.V.Flag) (J : ι → ℝ) : Prop where
  box : F.box c
  cheap : Capped (S.invoice F) 0
  pulse (i b) : Capped (R.pulse (P.x i) b F) (J i)

/-- High-accuracy insertion at a stated cost upper bound. -/
def Insert (c : ℝˢ) (F : S.V.Flag) (g : Scale) (cost : ℝ) : Prop :=
  ∃ Y : S.V.Flag, Y.box c ∧ Capped (S.invoice Y) cost ∧
    Y.nd ((C.play S.s P.mark).move F) ≺ₐ[R.B] 1 ∧
    ∀ d, P.Watch d →
      Y.leak d Y / S.V.dim ≤ₐ[C.G.res g.v]
        2 ^ Fintype.card ι * (F.leak d F / S.V.dim)

/-- Predicted sharp insertion cost. Rough bound is 2^card times this. -/
def bill (J : ι → ℝ) := P.ρ * ∑ i, J i
