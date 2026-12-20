module

public import OAI.NumberTheory.RankCircuits.Freeze.Booth
public import OAI.NumberTheory.RankCircuits.Freeze.Cruise
public import OAI.NumberTheory.RankCircuits.Dynamo.Second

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

set_option linter.unusedSectionVars false

variable {l : Low s} {X Y : z.Z.Pt} {p q : Permit}

theorem close_onto (x : z.Node p X) (y : z.Node q Y)
    (h : (X.d Y).val ≺ (U^914)⁻¹) :
    Close (z.onto l X) (z.onto l Y) := by
  rtrop only [h,(x.exposed l).d (y.exposed l)]

theorem node_tail (x : z.Node p X) (t : z.harp.Trail q X Y) : ∃ b, z.Node b Y :=
  ⟨.all _, (x.mono (p.le_all (le_max_left ..))).trans (t.mono (q.le_all (le_max_right ..)))⟩

def stub (k : ℕˢ) (r : Row) : Permit := .mk ★(fun s => s = r) (k+1)

theorem stub_mem {k r s} : s ∈ (stub k r).rows ↔ s = r := by
  unfold stub; standardize; exact Iff.rfl

theorem stub_retired {k r} : wick k ∉ pool (stub k r).retire :=
  wick_retire (by unfold stub; standardize; exact Nat.lt_succ_self _)

namespace Course
variable {C : Course z} {a : Bay} {h : Hist} {r : Row} {d : Duet} {t : ℝˢ} {c : gS.R}

theorem solo_node (o : h.OK) (rt : |t| ≤ horizon) :
    z.Node (.all h.retire) (z.harp.solo z.seed h r t) :=
  (z.harp.fired_activate_all z.seed o ((centered_one ..).mpr rt)).output

theorem remit (anchor : z.harp.Anchor z.seed a) (w : a.Within h)
    {f} (fresh : (h.snoc f).Fresh C.row) (rt : |t| ≤ horizon)
    (u : C.Saving l c (z.harp.solo z.seed h C.row t)) :
    C.Saving l c (z.harp.solo z.seed (h.snoc f) C.row t) := by
  have x := solo_node (z:=z) (r:=C.row) (anchor.ok w) rt
  have t : z.harp.Trail (stub h.retire f.row) _ (z.harp.stepMap h f (z.harp.solo z.seed h C.row t)) :=
    z.harp.trail_advance _ _ _ (stub_mem.mpr rfl) (fun _ => stub_retired)
  obtain ⟨_,y⟩ := node_tail x t
  refine (u.tail x t ?_).pay (close_onto y (solo_node (anchor.child_ok w _) rt) ?_)
  · rw [stub_mem]; intro e; rw [e] at fresh; simp at fresh
  · rw [Pt.d_comm]; xrtrop only [anchor.tap_moves w fresh rt] unfold [rQ]

theorem joint (anchor : z.harp.Anchor z.seed a) (ha : a.Has h d)
    (row : C.row = duetRow d 0)
    {β} (hβ : Center β) (u : C.Saving l c (z.harp.solo z.seed h C.row (ifst β))) :
    C.Saving l c (z.harp.twin z.seed h d β) := by
  have f : (h.snoc (.tap (duetRow d 1) (isnd β))).Fresh C.row := by
    rw [row]
    simp [ha.hor.2.2,duet_ne]
  have x := remit anchor ha.1 f hβ.1 u
  rw [row] at x
  refine x.pay (close_onto (solo_node (anchor.child_ok ha.1 _) hβ.1)
    (z.harp.fired_activate_all z.seed (anchor.ok ha.1) ((centered_both d _).mpr hβ)).output ?_)
  rw [Pt.d_comm]
  xrtrop only [anchor.after_v ha hβ] unfold [rQ]

end Course

namespace Cruise
variable (R : Cruise z) {a : Bay}

def pop := z.harp.probeAfter z.seed R.h R.C.duet (R.clocks 0)

theorem clocks0_a : ifst (R.clocks 0) = R.t := by rw [clocks_a]; standardize; exact add_zero _
theorem clocks0_b : isnd (R.clocks 0) = R.t := by rw [clocks_b]; standardize; exact add_zero _

variable {R}

theorem Valid.trail (v : R.Valid a) :
    z.harp.Trail (stub R.k R.C.tail) (R.pair 0) R.pop := by
  refine ((Instrument.Trail.self ..).fired_pulse ((Permit.allows_pulse ..).mpr
    ⟨?_,stub_mem.mpr rfl,stub_retired⟩)).output
  rw [clocks0_b]; trop only [v.time]

theorem Valid.pop_node (v : R.Valid a) : ∃ b, z.Node b R.pop :=
  node_tail (v.node (ns_std _)) v.trail

theorem Valid.passive (v : R.Valid a) :
    (office z l).D (R.C.inlaid l R.pop) ≤ (office z l).D (R.C.inlaid l (R.pair 0)) :=
  Course.inlaid_passive (v.node (ns_std _)) v.trail (fun h => duet_ne R.C.duet (stub_mem.mp h))

theorem Valid.pops (v : R.Valid a) (anchor : z.harp.Anchor z.seed a) :
    Close (z.onto l R.pop) (z.onto l (z.harp.solo z.seed
      (R.h.snoc (.pulse R.C.tail R.t)) R.C.row R.t)) := by
  obtain ⟨_,p⟩ := v.pop_node
  have hc : Center (R.clocks 0) := v.center (ns_std _)
  refine close_onto p (Course.solo_node (anchor.child_ok v.has.1 _) (by trop only [v.time])) ?_
  have d := anchor.after_pulse v.has hc
  rw [clocks0_b,clocks0_a] at d
  unfold pop Course.tail Course.row
  xrtrop only [d] unfold [rQ]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise
