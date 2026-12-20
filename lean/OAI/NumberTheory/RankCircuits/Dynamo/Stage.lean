/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Prefix

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA hiding Solo
open Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

/-- Activation stage on fuel f from X. -/
def stage (f : Fuel) (X : V.Pt) :=
  D.run Zoom.final 0 f X Zoom.final.terminal

/-- Single marker pulse after a stage. -/
def pulse (r : Row) (t : ℝˢ) (i : Marker) (X : V.Pt) :=
  (D.cost (.pulse r t i)).prox .unary (fun _ => X)

def single (r : Row) (x : Solo) (X : V.Pt) :=
  D.run Zoom.final 0 (.one r x.time) X x.site

def duoseg (r : Row) (y : Duo) (X : V.Pt) :=
  (D.single r y.a X).seg (D.single r y.b X) (ρ y.ratio)

open Classical in
/-- Move according to a command, with i the pulse axis. -/
def advance (i : Marker) (c : Cmd) (X : V.Pt) :=
  if c.Pulse then
    D.pulse c.row c.time i (D.stage (.one c.row c.time) X)
  else D.duoseg c.row c.duo X

@[legal] theorem legal_stage : Legal (@stage A _ E V) := by unfold stage; legal
@[legal] theorem legal_pulse : Legal (@pulse A _ E V) := by unfold pulse; legal
@[legal] theorem legal_single : Legal (@single A _ E V) := by unfold single; legal

@[legal] theorem legal_duoseg : Legal (@duoseg A _ E V) := by
  change Legal (fun (D : Instrument E V) r (y : Duo) X =>
    (D.single r y.a X).seg (D.single r y.b X) (topS.res' y.ratio (by trop)))
  legal

@[legal] theorem legal_advance : Legal (@advance A _ E V) := by unfold advance; legal

variable (i : Marker) (r : Row) (X Y : V.Pt)

theorem single_mk {t} (h : |t| ≤ horizon) (v) :
    D.single r (.mk t v) X = D.run Zoom.final 0 (.one r t) X v := by
  simp [single,clipTime_eq h]

theorem single_last {t} (h : |t| ≤ horizon) :
    D.single r (.last t) X = D.stage (.one r t) X :=
  D.single_mk r X h _

theorem duoseg_mk (x y) {u} (p : 0 ≤ u) (q : u ≤ 1) :
    D.duoseg r (.mk x y u) X = (D.single r x X).seg (D.single r y X) (ρ u) := by
  simp [duoseg,Duo.ratio_mk x y p q]

@[simp] theorem duoseg_duo (x : Solo) :
    D.duoseg r x.duo X = D.single r x X := by
  simp [Solo.duo,duoseg]

@[simp] theorem advance_chord (y) : D.advance i (.chord r y) X = D.duoseg r y X := by
  simp [advance]
@[simp] theorem advance_single (x) : D.advance i (.single r x) X = D.single r x X := by
  simp [Cmd.single]

theorem advance_tap {t} (h : |t| ≤ horizon) :
    D.advance i (.tap r t) X = D.stage (.one r t) X := by
  simp [Cmd.tap,D.single_last r X h]

theorem advance_pulse {t} (h : |t| ≤ horizon) :
    D.advance i (.pulse r t) X = D.pulse r t i (D.stage (.one r t) X) := by
  simp [advance,clipTime_eq h]

theorem stage_d (f) : (D.stage f X).d (D.stage f Y) ≤ X.d Y :=
  D.run_d _ _ _ Zoom.final_good damp_zero _
theorem single_d (x) : (D.single r x X).d (D.single r x Y) ≤ X.d Y :=
  D.run_d _ _ _ Zoom.final_good damp_zero _

theorem pulse_d (t) : (D.pulse r t i X).d (D.pulse r t i Y) ≤ X.d Y := by
  simpa [pulse,Weights.E_const] using
    ((D.cost (.pulse r t i)).stable .unary).d (fun _ => X) (fun _ => Y)

theorem duoseg_d (y) : (D.duoseg r y X).d (D.duoseg r y Y) ≤ X.d Y := by
  have p : 0 ≤ ρ y.ratio := by rtrop
  have q : ρ y.ratio ≤ 1 := by rtrop
  refine (Pt.d_seg_diag _ _ _ _ p q).trans ?_
  cash [D.single_d r X Y y.a,D.single_d r X Y y.b]

theorem advance_d (c) : (D.advance i c X).d (D.advance i c Y) ≤ X.d Y := by
  unfold advance
  split
  · exact (D.pulse_d ..).trans (D.stage_d ..)
  exact D.duoseg_d ..

theorem advance_box (c) {b} (p : 0 ≤ b) (x : X.box b) :
    (D.advance i c X).box b := by
  have k f v := D.run_box Zoom.final 0 f X v p x
  unfold advance
  split
  · exact (Loss.stable _ _).box _ (fun _ => k _ _)
  exact (k _ _).seg (k _ _) _

end OAI.NumberTheory.RankCircuits.Harp.Instrument
