module
public import OAI.NumberTheory.RankCircuits.Dynamo.ProbeNear
public import OAI.NumberTheory.RankCircuits.Dynamo.Second

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP

open Crystal.Deck

namespace Anchor

open Zoom

variable {D} {S : V.Pt} {P : Sync.Play V} {f : Ramp.Profile}
variable {a : Bay} (q : D.Anchor S a) (l : D.Listener S P f)
variable {h : Hist} {r : Row} (z : a.HasRow h r)
variable {d : Duet} (w : a.Has h d)

def line (q : D.Anchor S a) (z : a.HasRow h r) : Voice E V where
  D := D
  S := S
  p := h.permit
  X := D.start S h
  row := r
  physics := q.engine.toPhysics
  trail := D.trail_start S (q.ok z.1)
  fresh := by simpa using z.2.2

include q l

theorem attentive : (q.line z).Attentive := by
  refine ⟨⟨?_,?_⟩,?_,_,_,l⟩
  · intro t s u v b c j k e
    change D.soloD S h r t s =ₐ[uR] D.soloD S h r u v
    xrtrop only [q.spacing z b c j k e] unfold [rQ,uR]
  · intro t s u v b c j k e
    change D.heat S h r t - D.heat S h r s =ₐ[uR] D.heat S h r u - D.heat S h r v
    xrtrop only [q.heat_diff z b c j k e] unfold [rQ,uR]
  simpa [line,Voice.perm] using (q.ok z.1).retire


include z in
theorem heat_calibrated {t} (b : Voice.Midwatch t) :
    D.heat S h r t =ₐ[2] 1 :=
  (q.attentive l z).calibrated b

include z in
private theorem near_solo {t} (b : Voice.Midwatch t) {Y : V.Pt}
    (s : Close report Y (D.solo S h r t))
    (m : D.rateAt r t Y =ₐ[2] 1) :
    D.Touched h.retire r t Y := by
  have d : Y.d (D.solo S h r t) ≺ δ := by
    xrtrop unfold [δ,rQ]
  simpa [line,Voice.perm] using (q.attentive l z).touched b d m

include w

variable {c : Clocks}

omit l in
theorem twin_fires (b : Center c) :
    D.Fired (.all h.retire) S (.burn (both d c) spring) (D.twin S h d c) :=
  D.fired_activate_all S (q.ok w.1) ((centered_both ..).mpr b)


/-- Wick calibration at twin, horizontal and vertical. -/
theorem twin_touched (b : |ifst c| ≤ 16*W^3) (b' : |isnd c| ≤ 16*W^3) :
    D.Touched h.retire (duetRow d 0) (ifst c) (D.twin S h d c) ∧
    D.Touched h.retire (duetRow d 1) (isnd c) (D.twin S h d c) := by
  have k : Center c := ⟨by trop,by trop⟩
  have p := q.engine.toPhysics.pen0 (q.twin_fires w k)
  rw [both,D.penalty_pair,Loss.add_apply] at p
  constructor
  · let cmd := Cmd.tap (duetRow d 1) (isnd c)
    have z : (Bay.mk (h.snoc cmd) a.level).HasRow (h.snoc cmd) (duetRow d 0) :=
      ⟨by simpa using Bay.here (Bay.mk (h.snoc cmd) a.level),
       by simpa using w.hor.2.1, by simp [cmd,w.hor.2.2,duet_ne]⟩
    rw [show h.retire = (h.snoc cmd).retire by simp [cmd]]
    apply (q.snoc w.1 cmd).near_solo l z b (q.after_v w k)
    have g := q.hor_price w k
    rw [D.fire_apply,D.rate_one,D.penalty_one] at g
    unfold rateAt
    rtrop [q.heat_calibrated l w.hor b]

  · let cmd := Cmd.tap (duetRow d 0) (ifst c)
    have z : (Bay.mk (h.snoc cmd) a.level).HasRow (h.snoc cmd) (duetRow d 1) :=
      ⟨by simpa using Bay.here (Bay.mk (h.snoc cmd) a.level),
       by simpa using w.ver.2.1, by simp [cmd,w.ver.2.2,(duet_ne d).symm]⟩
    rw [show h.retire = (h.snoc cmd).retire by simp [cmd]]
    apply (q.snoc w.1 cmd).near_solo l z b' (q.after_h w k)
    have g := q.ver_price w k
    rw [D.fire_apply,D.rate_one,D.penalty_one] at g
    unfold rateAt
    rtrop [q.heat_calibrated l w.ver b']

end Anchor
end OAI.NumberTheory.RankCircuits.Harp.Instrument
