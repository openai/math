/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Harp.Clock
public import OAI.NumberTheory.RankCircuits.Marker.Pad
public import OAI.NumberTheory.RankCircuits.Marker.Passage
public import OAI.NumberTheory.RankCircuits.Hearth.Play

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Harp.Instrument
open NSA Igneous Sync Hearth Growth ScaleSeq Arena

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}

variable (D : Instrument E V)
variable (r : Row) (t : ℝˢ)

/-- Through-scale calculations will use these representatives,
not the costs themselves (in `topS.R`). -/
def pitchAt (x : Vec) (Y : V.Pt) : ℝˢ := (D.dense (axial E r t x) Y).val

def rateAt (Y : V.Pt) : ℝˢ := (D.dense (j E r t) Y).val

def penAt (Y : V.Pt) : ℝˢ := (D.dense (pen E r) Y).val

@[scoped trop_trigger pitchAt]
theorem pitchAt_nonneg (x Y) : 0 ≤ D.pitchAt r t x Y :=
  (Loss.nonneg ..)

@[scoped trop_trigger rateAt] theorem rateAt_nonneg (Y : V.Pt) : 0 ≤ D.rateAt r t Y :=
  (Loss.nonneg ..)

@[scoped trop_trigger penAt] theorem penAt_nonneg (Y : V.Pt) : 0 ≤ D.penAt r Y :=
  (Loss.nonneg ..)

def chime (Y : V.Pt) (i : Col) : topS.R := D.dense (axial E r t (hsingle i 1)) Y

@[legal] theorem legal_chime : Legal (@chime A E V) := by unfold chime dense; legal

/-- Through gS the mean rate reads the trace. -/
def TraceTune (Y : V.Pt) : Prop :=
  (Scale.sum (D.chime r t Y)).val =ₐ[gS.v] m * D.rateAt r t Y

/-- Through gS the physical-direction pitch is a quadratic form. -/
structure InTune (Y : V.Pt) : Prop where
  trace : D.TraceTune r t Y
  mod {x} : gS.Mod (hvnorm x) → gS.Mod (D.pitchAt r t x Y)
  scale {x : Vec} {a : ℝˢ} : gS.Mod (hvnorm x) → gS.Mod a →
    D.pitchAt r t (a • x) Y =ₐ[gS.v] a ^ 2 * D.pitchAt r t x Y
  para {x y} : gS.Mod (hvnorm x) → gS.Mod (hvnorm y) →
    D.pitchAt r t (x+y) Y + D.pitchAt r t (x-y) Y =ₐ[gS.v]
      2 * D.pitchAt r t x Y + 2 * D.pitchAt r t y Y

variable {r t}
variable (P : Sync.Play V)

/-- Covariant pitch readout under marker movement. -/
structure AfterMove (r : Row) (t : ℝˢ) (Y : V.Pt) (s : Move) (g : HGL Col ℝ) : Prop where
  trace : D.TraceTune r t (P s Y)
  pitch {x} : gS.Mod (hvnorm x) →
    D.pitchAt r t x (P s Y) =ₐ[gS.v] D.pitchAt r t (hmvec (htrans (hm g)) x) Y
  pen : gS.Tiny (D.penAt r (P s Y))
  timed : D.Timed r t (P s Y)

/-- Local spectral regularity input. -/
structure Resonant (r : Row) (t : ℝˢ) (Y : V.Pt) : Prop where
  tune : D.InTune r t Y
  after {s g} : Realizes s g → D.AfterMove P r t Y s g
  turn {s u} : Realizes s (wide u) → Turn u →
    D.rateAt r t (P s Y) =ₐ[gS.v] D.rateAt r t Y
  turnClose {s u x} : Realizes s (wide u) → Turn u → gS.Mod (hvnorm x) →
    gS.Tiny (len Y (P s Y)) →
    D.pitchAt r t x (P s Y) =ₐ[gS.v] D.pitchAt r t x Y

variable [A.BoxCompact]

/-- Output: through working sparse budget, pitch on the live subspace
is isotropic; moreover its value reads the rate, with negligible
deficit despite retirement and auxiliary bit coordinates. -/
def ClearTone (S : V.Pt) : Prop :=
  ∀ {p : Permit} {f c r t Y}, RetireOK p.retire →
  D.Fired p S (.burn f c) Y → f.Has r t →
  ∀ x : ScoreVec, (∀ i, i ∉ pool p.retire → x i = 0) →
    hvnorm x ≼ₐ[scoreBudget] 1 →
    D.pitchAt r t (pad x) Y =ₐ[scoreBudget] hvnorm x ^ 2 * D.rateAt r t Y

def Tuned (S : V.Pt) : Prop :=
  ∀ {p d Y r t}, D.Fired p S d Y → d.Has r t → D.Resonant P r t Y

end Harp.Instrument
end OAI.NumberTheory.RankCircuits
