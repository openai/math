module

public import OAI.NumberTheory.RankCircuits.Dynamo.Euler

public import OAI.NumberTheory.RankCircuits.Freeze.Remit
public import OAI.NumberTheory.RankCircuits.Crystal.Pursuit
public import OAI.NumberTheory.RankCircuits.Bard.Gate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]
variable [Rails]
variable [z.Ukulele] [z.Printer] [z.Airtime]

variable [z.Weld] [z.RichHarp]

namespace Course

theorem spark_pos {l : Low s} {p : Permit} {X : z.Z.Pt} (n : z.Node p X)
    {r t} (h : |t| ≤ clockCap) :
    z.Exposed l (z.spark (.one r t) X) ∧ z.StageRow r t (z.spark (.one r t) X) :=
  let a := (n.mono (p.le_all le_rfl)).fired_spark (f:=.one r t) (by simp [h,burnOK_one])
  ⟨Archive.Node.exposed l a.output, Archive.Fired.stageRow a (by simp)⟩

variable {C : Course z} {p : Permit} {t : ℝˢ}

theorem issued (ld : z.Pursuit) (ready : Ready z.E t C.gamma) (ht : |t| ≤ horizon)
    (l : Low s) {X : z.Z.Pt} (n : z.Node p X) (f : C.row ∉ p.rows)
    {y} (e : z.Exposed l y) (b : y.d (z.spark (.one C.row t) X) ≤ topS.res (U^910)) :
    Limit ((office z l).D (C.inlaid l y)) := by
  let hot := z.spark (.one C.row t) X
  let c := t + hlog (s.a / anchorFreq)
  have h : |t| ≤ clockCap := by trop only [ht]
  have g : |c| ≤ clockCap := by unfold c; trop only [ht,Archive.fChase_lag l]
  obtain ⟨w,v⟩ := spark_pos (l:=l) (r:=C.row) n g
  refine low_limit w (swing_low w ready h v) ?_
  let x := z.onto l hot
  let u := z.fChase s C.duet (z.onto l (z.spark (.one C.row c) X))
  have left : (z.onto l y).d x ≼ coin := by
    unfold x hot; rtrop only [e.d (spark_pos (r:=C.row) n h).1,b]
  have right : (x.d u).val ^ 2 ≤ U^1801 := ld.near (a:=C.duet) l n f h g rfl
  change (z.onto l y).d u ≼ _
  rtrop only [left,right,(z.onto l y).d_triangle x u]

variable {h : Hist}

def balance (C : Course z) (l : Low s) (h : Hist) (t : ℝˢ) :=
  (office z l).D (C.inlaid l (z.harp.solo z.seed h C.row t))

abbrev balanceOf (C : Course z) (l : Low s) (h : Hist) (t : ℝˢ)
    (_ : h.OK) (_ : |t| ≤ horizon) := C.balance l h t

omit [z.Weld] [z.RichHarp] in
@[legal] theorem legal_balanceOf :
    Legal (fun C : Course z => fun s (l : Low s) => C.balanceOf l) := by
  change Legal (fun C : Course z => fun s (l : Low s) h t o ht =>
    (office z l).D (C.insert s (z.ontoFit l (z.harp.solo z.seed h C.row t)
      ((solo_node o ht).exposed l).fits)))
  legal

theorem bond (ld : z.Pursuit) (physics : z.harp.Physics z.seed)
    (ready : Ready z.E t C.gamma) (ht : |t| ≤ horizon)
    (l : Low s) (o : h.OK) (f : h.Fresh C.row) :
    Limit (C.balance l h t) := by
  have n := z.harp.trail_start z.seed o
  have fr := (h.permit_not_rows _).mpr f
  exact issued ld ready ht l n fr ((solo_node o ht).exposed l)
    (Zoom.Voice.track ⟨_,_,_,_,_,physics,n,fr⟩ ht)

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Course
