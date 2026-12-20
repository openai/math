module
public import OAI.NumberTheory.RankCircuits.Dynamo.Flights
public import OAI.NumberTheory.RankCircuits.Carillon.Unison

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp Square HX Tunnel Crystal.Deck Harp.Instrument
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable [PlaceAPI] [Rails]
variable {z : Archive} [z.Ukulele] [z.Printer] [z.Airtime]
variable {s : Slot} (l : Low s)

open Sync

/-- Motion representation. -/
def markerPlay (z : Archive) [z.Ukulele] : Sync.Play z.Z where
  toFun := z.motion
  map_one' := z.motion_one
  map_mul' := z.motion_mul

/-- Step and motion assumptions together. -/
structure Sky (z : Archive) [z.Ukulele] [z.Printer] (f : Ramp.Profile) : Prop where
  aero : z.Aero
  unison : z.harp.Unison z.seed z.markerPlay f

omit [z.Printer] [z.Airtime] in
theorem exposed_motion {Y : z.Z.Pt} (k : z.Exposed l Y) (m) :
    z.Exposed l (z.motion m Y) := k.drive (varnish_pm ..)

omit [z.Airtime] in
@[trop_trigger sight] theorem sight_nn (r h d c u b v m n) :
    0 ≤ z.sight l r h d c u b v m n := by unfold sight; rtrop

namespace Sky

variable {f} (p : z.Sky f) {a : Bay} (q : z.harp.Anchor z.seed a)
variable {h : Hist} {d : Duet} (w : a.Has h d)
variable {m m' : Move} {x : ScoreVec} (mark : Passage h.retire m m' x)
variable {c c' b b' : Clocks}

include p mark in
theorem diag (o : h.OK) (d : Duet) (k : Center c) (k' : Center c') :
    z.sight l (std false) h d c 0 c' 0 m m' ^ 2 =ₐ[scoreBudget]
      (z.harp.twinD z.seed h d c c').val ^ 2 + f.sum x := by
  have node {c} (n : Center c) :
      z.Node (.all h.retire) (z.harp.twin z.seed h d c) :=
    (z.harp.fired_activate_all z.seed o ((centered_both d c).mpr n)).output

  have e : ((z.motion m (z.harp.twin z.seed h d c)).d
      (z.motion m' (z.harp.twin z.seed h d c'))).val ^ 2 =ₐ[scoreBudget]
      (z.harp.twinD z.seed h d c c').val ^ 2 + f.sum x :=
    p.unison.cross (by simpa using o.retire) (node k) (node k') (by simpa using mark)
  have u := z.exposed_twin l o d k
  have v := z.exposed_twin l o d k'
  have t := (exposed_motion l u m).d (exposed_motion l v m')
  unfold motion at e t
  rw [u.onto_perm,v.onto_perm] at t
  unfold sight look
  rw [z.thrust_zero l,Arena.Obj.Iso.one_apply,Arena.Obj.Iso.one_apply]
  unfold poolMotion
  xrtrop only [t,e]

include p q w mark

/-- The angled observation has the same distance as the diagonal one. -/
theorem sandwich [z.Weld]
    (rem : Hy Bool) {L : Turns} {u u'}
    (k : Center c) (k' : Center c') (t : Center b) (t' : Center b')
    (small : SmallAngle u) (small' : SmallAngle u')
    (g : Fits (via L) c 0 b u) (g' : Fits (via L) c' 0 b' u') :
    z.sight l rem h d b u b' u' m m' =ₐ[Q 120]
      z.sight l (std false) h d c 0 c' 0 m m' := by

  obtain ⟨A,r,middle,left,right⟩ := q.clamps w
  obtain ⟨dl1,dl2,L1,L2,j2,j1⟩ := left
  obtain ⟨dr1,dr2,R1,R2,v1,v2⟩ := right

  have o := q.ok w.1
  have stable {e} (n : A.At 180 h e) :
      z.sight l (std false) h e c 0 c' 0 m m' =ₐ[Q 120]
        z.sight l (std false) h d c 0 c' 0 m m' := by
    have sq : (z.harp.twinD z.seed h e c c').val ^ 2 =ₐ[Q 120]
        (z.harp.twinD z.seed h d c c').val ^ 2 := by
      xrtrop only [r.twinD_eq n middle k k',q.engine.twin_bound o n.free k k']
        unfold [rQ]
    xtrop only [sq,p.diag l mark o e k k',p.diag l mark o d k k']

  have toRight {e e'} (n : A.At 180 h e) (n' : A.At 180 h e') (ne : Adjacent e e') :=
    p.aero.lesser l r n n' ne (via L)
      k t small_zero small g k' t' small_zero small' g' m m'

  have fromLeft {e e'} (n : A.At 180 h e) (n' : A.At 180 h e') (ne : Adjacent e e') :=
    p.aero.lesser l r n n' ne (via L⁻¹)
      t k small small_zero g.back t' k' small' small_zero g'.back m m'
  simp only [src_via,dst_via] at toRight fromLeft

  have : rem = std false ∨ rem = std true := by standardize; grind
  rcases this with rfl | rfl
  · trop only [toRight L1 middle j1,fromLeft middle R1 v1,stable L1,stable R1]
  have inside := p.aero.lesser l r L1 middle j1 outwards t t small small (by simp)
    t' t' small' small' (by simp) m m'
  have back := p.aero.lesser l r middle R1 v1 inwards t t small small (by simp)
    t' t' small' small' (by simp) m m'
  rw [src_outwards,dst_outwards] at inside
  rw [src_inwards,dst_inwards] at back
  trop only [inside,back,toRight L2 L1 j2,fromLeft R1 R2 v2,stable L2,stable R2]

theorem seen_sq [z.Weld]
    (rem : Hy Bool) {L : Turns} {u u'}
    (k : Center c) (k' : Center c') (t : Center b) (t' : Center b')
    (small : SmallAngle u) (small' : SmallAngle u')
    (g : Fits (via L) c 0 b u) (g' : Fits (via L) c' 0 b' u')
    (size : f.sum x ≼ₐ[Q 120] 1) :
    z.sight l rem h d b u b' u' m m' ^ 2 =ₐ[Q 120]
      (z.harp.twinD z.seed h d c c').val ^ 2 + f.sum x := by

  have o := q.ok w.1
  xrtrop only [size,p.diag l mark o d k k',
    p.sandwich l q w mark rem k k' t t' small small' g g',
    q.engine.twin_bound o w.2.2 k k']

end Sky
end OAI.NumberTheory.RankCircuits.Archive
