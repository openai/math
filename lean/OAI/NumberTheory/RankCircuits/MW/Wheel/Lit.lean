/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Palette.Anchor
public import OAI.NumberTheory.RankCircuits.MW.Tango.Camera
public import OAI.NumberTheory.RankCircuits.SPD.Charge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Palette

open NSA Growth HX HX.Obj Square Cabinet Assembly
open Tango hiding Panel
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S} {ι : Type} [Fintype ι] [DecidableEq ι]
  (P : Palette R ι)

/-- Marker panel chart lit for this palette. Isometry in standard part; energy
calibrated along the simple integral poles (axes / bisectors). Includes a box cap. -/
structure Lit (c : ℝˢ) (Y : Panel ι → S.V.Flag) : Prop where
  cap : R.Cap c
  box (p) : (Y p).box c
  iso (p q) : HasSt ((Y p).nd (Y q) ^ 2) (p.dsq q)
  matches_price (L p) (b) : Capped (R.pulse (P.loop L) b (Y p)) (p.price L.real)
  supports (L p) {e} : Blue e → ∀ t : ℝ, 0 < t →
    ∀ F : S.V.Flag, F.box c → (Y p).nd F ≼ 1 →
    up (p.price L.real) * (1 + ((Y p).nd F ^ 2 + 3*up t^2 -
        (Y (p.flow L.real t)).nd F ^ 2)/(2*up t)) ≤ₐ[2] R.energy (P.loop L) e F

/-- Axis bills. -/
def dues (p : Panel ι) (i : ι) := p.price (Pi.single i 1)

theorem bill_dues (p : Panel ι) : P.bill (dues p) = P.ρ * p.swap.charge := by
  rw [bill,Panel.charge_sum]; rfl


theorem single_real (i : ι) : (Pole.single i).real = Pi.single i 1 := by
  ext
  simp [Pole.real,Pole.vec,Pi.single_apply]

theorem real_ne (L : Pole ι) : L.real ≠ 0 := by
  intro h
  cases L with
  | single i =>
    simpa [single_real] using congrFun h i
  | plus i j k =>
    simpa [Pole.real,Pole.vec,Pi.single_apply,k] using congrFun h i
  | minus i j k =>
    simpa [Pole.real,Pole.vec,Pi.single_apply,k] using congrFun h i

theorem Lit.anchor {P : Palette R ι} {c Y} (h : P.Lit c Y)
    {p} (cheap : Capped (S.invoice (Y p)) 0) : P.Anchor c (Y p) (dues p) where
  box := h.box p
  cheap := cheap
  pulse i b := by
    rw [dues,←single_real]
    exact h.matches_price (.single i) p b
