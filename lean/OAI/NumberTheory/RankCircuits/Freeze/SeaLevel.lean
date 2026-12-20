module

public import OAI.NumberTheory.RankCircuits.Freeze.Tidepool
public import OAI.NumberTheory.RankCircuits.Freeze.Catwalk
public import OAI.NumberTheory.RankCircuits.Freeze.Fall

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

set_option linter.unusedSectionVars false

namespace Cruise
variable {R : Cruise z} {l : Low s} {a : Bay} {c : gS.R}

structure Placid (R : Cruise z) (l : Low s) (c : gS.R) : Prop where
  pop : Flat (office z l) c (R.C.inlaid l R.pop)
  flags {x : Chamber (Port z.E)} {m} (xm : x ∈ (playbill z.E).banks) (c₁ : R.Sailed x.h m) :
    Flat (office z l) c (R.reached l x.h m)

variable {x y b : Chamber (Port z.E)} {m n o : Move}

theorem Geometry.close (geo : R.Geometry)
    (h : R.Sailed x.h m) (k : R.Sailed y.h n) (p : R.Sailed b.h o)
    (ch : x.chord y (1/2) = b) :
    Close ((R.reached l x.h m).seg (R.reached l y.h n) (1/2)) (R.reached l b.h o) := by
  unfold reached
  rw [← Arena.Obj.Iso.map_seg]
  exact (geo.half l h k p (by standardize; exact ch)).iso _

def home (z : Archive) : Chamber (Port z.E) := (0 : Panel _).chamber 0

theorem sails_home : R.Sailed (home z).h 1 := by
  refine ⟨ns_std _,?_⟩
  rw [show (home z).h.panel = 0 by standardize; exact Panel.panel_chamber ..,
    show (0 : Pano z).c = std 1 by standardize; rfl]
  exact aboard_one

theorem reached_home : R.reached l (home z).h 1 = R.C.inlaid l (R.pair 0) := by
  rw [show (home z).h = (0 : Pano z).chamber 0 by standardize; rfl,
    reached,R.look_zero,z.poolMotion_one l]
  rfl

namespace Prize

variable (q : R.Prize l c) (anchor : z.harp.Anchor z.seed a) (v : R.Valid a)
include q anchor v

theorem low {d} (pos : 1 ≤ d) (f : Fall z.E d x)
    (i : Marquee) (ei : (playbill z.E).pilots i = f.pilot) :
    ∃ m, R.Sailed x.h m ∧ Budget (office z l) c (R.reached l x.h m) := by
  have fair := f.fair _
  have sx : NS x.h := ns_std _
  let m := sail z.E R.k f.pilot
  have sailed : R.Sailed x.h m := by
    refine ⟨sx,?_⟩
    rw [show x.h.panel.c = std x.c by standardize; rfl,← f.arrive]
    exact aboard_sail fair
  refine ⟨m, sailed, ?_⟩
  obtain ⟨g,agg⟩ := f.retreat _ pos v.ready v.clock (by trop only [v.time]) rfl R.k
  obtain ⟨D,r,gamma,fund⟩ := q.fund d pos _ i (by rw [ei]) g
  rw [show R.t - std (d:ℝ) = ifst (R.clocks x.h.panel) by
    rw [clocks_a,sub_eq_add_neg]; congr 1; standardize; exact f.low.symm] at fund
  have n := sx.ch_panel
  have t : D.Saving l c (R.pair x.h.panel) :=
    Course.joint anchor v.has r (v.center n) fund
  rw [reached,R.look_ex]
  refine Course.angled (t.pull (v.exposed l n) r (by rwa [gamma])) (small_shear l sx.ch_theta) ?_
  rw [← R.look_ex]; exact v.crossing l fair sx

variable (geo : R.Geometry)
include geo

theorem budget (xm : x ∈ (playbill z.E).banks) (h : R.Sailed x.h m) : Budget (office z l) c (R.reached l x.h m) := by
  obtain ⟨_,pos,u,w,fu,fw,iu,iw,eu,ew,e⟩ := (playbill z.E).chord xm
  obtain ⟨_,su,bu⟩ := q.low anchor v pos fu iu eu
  obtain ⟨_,sw,bw⟩ := q.low anchor v pos fw iw ew
  exact bu.mid bw (geo.close su sw h e)

theorem placid : R.Placid l c where
  pop := q.pulse
  flags {x m} xm h := by
    have f : Flat (office z l) c (R.reached l (home z).h 1) :=
      (q.budget (x := home z) anchor v geo (playbill z.E).front_mem sails_home).flat q.pulse (by
        rw [reached_home]; exact v.passive)
    let y := x.chord (home z) 2
    have e : x.chord y (1/2) = home z := by
      have t := x.chord_chord (home z) 0 2 (1/2)
      rw [Chamber.chord_zero, show ((1:ℝ)-1/2)*0+1/2*2=1 by norm_num, Chamber.chord_one] at t
      exact t
    have k := R.sailed (x:=y.h) (ns_std _)
    exact (f.balanced (q.budget anchor v geo xm h)
      (q.budget anchor v geo ((playbill z.E).back xm) k)
      (geo.close h k sails_home e)).1

end Prize

namespace Placid

variable (p : R.Placid l c)
include p

theorem base : Flat (office z l) c (R.C.inlaid l (R.pair 0)) :=
  reached_home (z:=z) (R:=R) (l:=l) ▸ p.flags (playbill z.E).front_mem sails_home

theorem keeps (geo : R.Geometry)
    (xm : x ∈ (playbill z.E).banks) (ym : y ∈ (playbill z.E).banks)
    (h : R.Sailed x.h m) (k : R.Sailed y.h n) :
    ((office z l).P (R.reached l x.h m)).d ((office z l).P (R.reached l y.h n)) =ₐ[2]
      (R.reached l x.h m).d (R.reached l y.h n) :=
  let t := R.sailed (x:=(x.chord y (1/2)).h) (ns_std _)
  ((p.flags ((playbill z.E).mid xm ym) t).balanced (p.flags xm h).budget (p.flags ym k).budget (geo.close h k t rfl)).2

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise.Placid
