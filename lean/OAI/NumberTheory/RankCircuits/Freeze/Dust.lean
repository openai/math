module

public import OAI.NumberTheory.RankCircuits.Freeze.DryLand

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
variable {R : Cruise z} (l : Low s) {a : Bay}
variable (h : R.Geometry) (v : R.Valid a) {p q : Pano z}
include h v

private theorem dust (np : NS p) (nq : NS q) :
    (R.land l p).UITail (R.land l q) := by
  intro b pos infi
  let t := topS.res b.val
  have k := (office z l).tail (R.fore l p) (R.fore l q) (-b)
  unfold land fore Course.inlaid
  unfold fore Course.inlaid at k
  rw [(R.C.insert s).tail] at k
  have et : Arena.Tracks t b := by
    conv_rhs => rw [← Scale.res_val b]
    exact tracks_res (by trop only) (by rtrop only)
  have e := (v.exposed_bow l np).tail (v.exposed_bow l nq)
    (a := -t) (b := -b) (by rtrop only [et,infi,pos])
  have u := (h.ui np nq).pos (a := t)
    (by rtrop only [et,infi,pos]) (by rtrop only [et,infi,pos])
  rtrop only [k,e,u]

theorem land_ui (np : NS p) (nq : NS q) :
    (R.land l p).UI (R.land l q) :=
  ⟨dust l h v np nq,dust l h v nq np⟩

private theorem still (n : NS p) (one : p.c = std 1) :
    (R.bow p).d (R.pair p) ≺ 1 := by
  have m : R.Accepts p 1 := ⟨n,one.symm ▸ aboard_one⟩
  have e := h.sharp v (R.accepts n) m
  rw [z.motion_one,Arena.Obj.Iso.one_apply,hdist_self,← bow] at e
  rtrop only [e]

omit h v in
private theorem envelope_tail {A : Arena g} {V : A.Obj} (E : Envelope V) (X Y : V.Pt) (u)
    (d : (E.P X).d (E.P Y) =ₐ[2] X.d Y) (b : X.d Y ≼ 1) :
    (E.P X).tail (E.P Y) u =ₐ[2] X.tail Y u := by
  have p := (E.P X).tail_sum (E.P Y) u
  have q := X.tail_sum Y u
  rw [Pt.d_shift_sq,E.tr,E.tr] at p
  rw [Pt.d_shift_sq] at q
  have k : ((E.P X).tail (E.P Y) u - X.tail Y u)^2 ≤
      (X.d Y - (E.P X).d (E.P Y)) * (X.d Y + (E.P X).d (E.P Y)) := by
    cash [E.tail X Y u,E.tail Y X (-u)]
  trop only [d,b,E.d X Y,k]

private theorem anti_fore (x : ℝ) :
    (R.fore l 0).tail (R.fore l (polar _)) (gS.ofReal x) =ₐ[2]
      gS.ofReal (Normal.tail (Real.sqrt 2) x) := by
  have e := h.anti x
  have diff := (R.bow 0).abs_tail_sub (R.bow (polar _)) (R.pair 0) (R.pair (polar _)) (topS.ofReal x)
  have sx := still h v (p:=0) (ns_std _) (by standardize; rfl)
  have sy := still h v (p:=polar _) (ns_std _) (by unfold polar; standardize; rfl)
  unfold fore Course.inlaid
  rw [(R.C.insert s).tail]
  rtrop only [e,diff,sx,sy,(v.exposed_bow l (p:=0) (ns_std _)).tail
    (v.exposed_bow l (p:=polar _) (ns_std _)) (a:=topS.ofReal x) (b:=gS.ofReal x)
    (by rtrop only)]

theorem land_anti {c} (f : R.Placid l c) (x : ℝ) :
    (R.land l 0).tail (R.land l (polar _)) (gS.ofReal x) =ₐ[2]
      gS.ofReal (Normal.tail (Real.sqrt 2) x) := by
  have k := (R.accepts (p:=0) (ns_std _)).sails (u:=0) (ns_std _)
  have p := (R.accepts (p:=polar _) (ns_std _)).sails (u:=0) (ns_std _)
  have d := h.retained f k p
  have e := h.reached l k p
  rw [v.reached_zero l (p:=0) (ns_std _),v.reached_zero l (p:=polar _) (ns_std _)] at d e
  rw [HPanel.hdist_chamber] at e
  have m := (ns_iff_hdist (0 : Panel (Port z.E))).mp (show NS (polar z) from ns_std _)
  change hdist (polar z) 0 ≼ 1 at m
  rw [hdist_comm] at m
  unfold land
  trop only [envelope_tail _ _ _ (gS.ofReal x) d (by rtrop only [e,m]),anti_fore l h v x]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise
