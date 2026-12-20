module

public import OAI.NumberTheory.RankCircuits.Freeze.Money
public import OAI.NumberTheory.RankCircuits.Freeze.Float
public import OAI.NumberTheory.RankCircuits.Freeze.Amend
public import OAI.NumberTheory.RankCircuits.Freeze.FreeRide
public import OAI.NumberTheory.RankCircuits.Rocket.Remote

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Hearth Dynamo

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]
variable [Rails]

variable (l : Low s)

abbrev office (z : Archive) (l : Low s) := (z.localTube l).symm.envelope

theorem office_free {X} (h : z.Exposed l X) :
    (office z l).D (z.onto l X) = 0 :=
  let ⟨_,k⟩ := h.lower
  (Tube.link_iff _ _ _ |>.mp k.symm).1

namespace Course
variable (C : Course z)

abbrev inlaid (X : z.Z.Pt) := C.insert s (z.onto l X)

abbrev Saving (c : gS.R) (X : z.Z.Pt) := Budget (office z l) c (C.inlaid l X)

omit [Rails] in
include l in
theorem remote {r} (ne : r ≠ C.row) : z.Remote (C.insert s) r := by
  rintro i ⟨v,e⟩
  have t := varnish_noteLine i
  rw [noteLine,e] at *
  exact C.commute_pluck l ne t

variable {C l} {X Y : z.Z.Pt} {p q : Permit} {c : gS.R}

theorem inlaid_passive [z.Ukulele] [z.Printer] [z.Airtime] (x : z.Node q X)
    (h : z.harp.Trail p X Y) (m : C.row ∉ p.rows) :
    (office z l).D (C.inlaid l Y) ≤ (office z l).D (C.inlaid l X) :=
  Archive.far_passive l h x _ fun _ hr => C.remote l fun e => m (e ▸ hr)

theorem Saving.tail [z.Ukulele] [z.Printer] [z.Airtime] (u : C.Saving l c X) (x : z.Node q X)
    (h : z.harp.Trail p X Y) (m : C.row ∉ p.rows) :
    C.Saving l c Y :=
  Budget.mono u (inlaid_passive x h m)

theorem Saving.pay (u : C.Saving l c X) (k : Close (z.onto l X) (z.onto l Y)) :
    C.Saving l c Y :=
  Budget.pay u (k.iso _)

theorem Saving.pull (u : C.Saving l c X) (x : z.Exposed l X) {m} {D : Course z}
    (e : C.row = D.row)
    (a : MostTiles (fun b => ∀ i, C.gamma i b = pullPole m (D.gamma i) b)) :
    Budget (office z l) c (D.insert s (z.poolMotion s m (z.onto l X))) := by
  rw [insert_amend x.link m e.symm (a.mono fun _ h i => (h i).symm)]
  exact Budget.mono u (Tube.map_D _ (z.localTube_varnish l (varnish_pm _ _)).symm _).le

theorem angled {y} (h : Budget (office z l) c (C.insert s y))
    {j} (small : SmallStep s j)
    (near : (C.insert s (z.lunge s C.duet j y)).Near (QS 1300)
      (inbound s (C.torch.returner j) (C.insert s y))) :
    Budget (office z l) c (C.insert s (z.lunge s C.duet j y)) :=
  (h.mono (Tube.map_D _ (C.torch.returner_couple l small).symm _).le).pay (by rtrop only [near.symm])

theorem low_limit (h : z.Exposed l X)
    (near : (C.insert s (z.fChase s C.duet (z.onto l X))).Near (QS 1300)
      (inbound s (C.dropper s.a) (z.onto l X)))
    (d : (z.onto l Y).d (z.fChase s C.duet (z.onto l X)) ≼ coin) :
    Limit ((office z l).D (C.inlaid l Y)) := by
  let i := inbound s (C.dropper s.a)
  have m : (office z l).D (i (z.onto l X)) = 0 :=
    (Tube.map_D _ (C.scaled_couple l).symm _).trans (office_free l h)
  apply Limit.ball m
  rw [Pt.d_comm]
  let k := z.fChase s C.duet (z.onto l X)
  have b := (C.inlaid l Y).d_triangle (C.insert s k) (i (z.onto l X))
  rw [inlaid,(C.insert s).d] at b
  unfold k i at b
  unfold inlaid i
  rtrop only [b,d,near]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Course
