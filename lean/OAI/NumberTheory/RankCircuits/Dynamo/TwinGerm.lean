module
public import OAI.NumberTheory.RankCircuits.Dynamo.AnchorLive
public import OAI.NumberTheory.RankCircuits.Keelson.Flat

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

open HighSeas

variable {c b : Clocks}
variable (x : ifst b - ifst c ≼ 1) (y : isnd b - isnd c ≼ 1)


variable (cc : Center c) (cb : Center b)
include q l w cc cb x y

theorem twin_germ :
    D.twinD S h d c b^2 -
      (ρ (ifst b - ifst c)^2 * (q.line w.hor).pace +
       ρ (isnd b - isnd c)^2 * (q.line w.ver).pace) ≺ 1/uR^1841 := by
  have g := (q.attentive l w.hor).germ cc.1 cb.1 x
  have f := (q.attentive l w.ver).germ cc.2 cb.2 y
  have s : D.twinD S h d c b^2 =ₐ[uR]
      (q.line w.hor).arcD (ifst c) (ifst b)^2 +
      (q.line w.ver).arcD (isnd c) (isnd b)^2 := by
    change _ =ₐ[uR] D.soloD S h (duetRow d 0) (ifst c) (ifst b)^2 +
      D.soloD S h (duetRow d 1) (isnd c) (isnd b)^2
    xrtrop only [q.square w cc cb] unfold [rQ,uR]
  trop


theorem twin_standard :
    (D.twinD S h d c b).val ^ 2 =ₐ[2] separation c b := by
  have g : D.twinD S h d c b^2 =ₐ[2]
      ρ (ifst b - ifst c)^2 + ρ (isnd b - isnd c)^2 := by
    have m : ρ (ifst b - ifst c) ≼ 1 ∧ ρ (isnd b - isnd c) ≼ 1 := by rtrop
    xtrop only [m,q.twin_germ l w x y cc cb,(q.attentive l w.hor).pace,
      (q.attentive l w.ver).pace]
  rw [separation,sub_sq_comm (ifst c),sub_sq_comm (isnd c)]
  xrtrop only [x,y,g]

theorem twin_defect {e} (ce : Center e)
    (u : ifst e = (ifst c + ifst b)/2) (v : isnd e = (isnd c + isnd b)/2) :
    Polygon.defect (D.twin S h d c) (D.twin S h d e) (D.twin S h d b) ≺ 1/uR^1841 := by
  have a := q.twin_germ l w x y cc cb
  have p := q.twin_germ l w (by trop) (by trop) cc ce
  have r := q.twin_germ l w (by trop) (by trop) ce cb
  have half (c b e : ℝˢ) (m : b-c ≼ 1) (h : e = (c+b)/2) :
      ρ (e-c) = ρ (b-c)/2 ∧ ρ (b-e) = ρ (b-c)/2 := by xrtrop only [m,h]

  have eq (x y a b : 𝕜) :
      (x/2)^2*a + (y/2)^2*b = (x^2*a+y^2*b)/4 := by ring
  rw [(half _ _ _ x u).1,(half _ _ _ y v).1,eq] at p
  rw [(half _ _ _ x u).2,(half _ _ _ y v).2,eq] at r
  rw [Polygon.defect, ← twinD, ← twinD, ← twinD]
  trop only [a,p,r]
end Anchor
end OAI.NumberTheory.RankCircuits.Harp.Instrument
