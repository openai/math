module

public import OAI.NumberTheory.RankCircuits.Freeze.Portamento
public import OAI.NumberTheory.RankCircuits.Rocket.Stereo
public import OAI.NumberTheory.RankCircuits.Backpost.Pulse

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

variable {A : Arena gS} {V : A.Obj}

def Pop (J : Loss V) (X : V.Pt) :=
  ∀ Z, 5/2 ≤ₐ[2] J Z + Z.d X ^ 2 / 2

theorem Pop.near {J : Loss V} {X Y : V.Pt} (h : Pop J X) (n : X.d Y ≺ 1) : Pop J Y := by
  intro Z
  by_cases b : Z.d Y ≼ 1
  · refine (h Z).trans ?_
    xtrop only [Z.d_triangle Y X,n,X.d_comm Y,b]
  trop only [b]

theorem pop_project {J : Loss V} {X Y : V.Pt}
    (r : J.Response X Y) (E : Envelope V)
    (b : 5/2 ≤ₐ[2] J Y + Y.d X ^ 2 / 2) (d : Y.d X ≼ 1)
    (a : J (E.P Y) ≤ J Y) (p : E.D X =ₐ[2] E.D Y) :
    Pop J (E.P X) := by
  intro Z
  obtain ⟨δ,m,e⟩ : ∃ δ, 0 ≤ δ ∧ δ^2 = 2*|E.D X - E.D Y| := by
    have := (2*|E.D X - E.D Y|).sqrt_props
    rw [max_eq_left (by positivity)] at this
    exact ⟨_,this⟩
  trop only [r.pulse E a m (by cash) Z,p,e,d,b]

variable {l : Low s} {c : gS.R} {J : Loss z.Z} {K : Loss (z.Pool s)}

theorem Snap.pop {X Y} (h : Snap J X Y) (sim : z.Simulcast l J K)
    (x : z.Exposed l X) (y : z.Exposed l Y)
    (i : (z.Pool s).Aut) (eq : ∀ Z, K (i Z) = K Z)
    (p : Flat (office z l) c (i (z.onto l X)))
    (q : Flat (office z l) c (i (z.onto l Y))) :
    Pop K ((office z l).P (i (z.onto l X))) := by
  let F := J.envelope.P X
  have r : K.Response (z.onto l X) (z.onto l F) := by
    intro Z; cash only [sim.moreau_gap x Z] unfold [F]
  have k : Close (z.onto l Y) (z.onto l F) := by
    have g := (J.response_envelope X).gap Y
    rw [Pt.d_comm _ X,Pt.d_comm _ X,Pt.d_comm _ Y] at g
    unfold F
    rtrop only [g,y.d (sim.moreau_exposed x),h.almost.same (by trop) (by trop) (J.envelope.P X)]
  apply pop_project (r.act i eq)
  · rw [eq,i.d]; unfold F; rtrop only [h.burst,sim.moreau x]
  · rw [i.d]; unfold F; rtrop only [h.finite,sim.moreau x]
  · obtain ⟨_,m⟩ := sim.2; exact m.symm.passive _
  · exact p.2.trans (q.pay (k.iso i)).2.symm

namespace Cruise.Presto
variable {R : Cruise z} (h : R.Presto) {p : Pano z}
include h

theorem pop (sim : z.Simulcast l J K) (eq : ∀ Z, K (R.C.insert s Z) = K Z)
    (n : Snap J (R.pair 0) R.pop) (t : R.Placid l c) :
    Pop K (R.land l 0) := by
  obtain ⟨_,v,_⟩ := h.played
  obtain ⟨_,w⟩ := v.pop_node
  exact (n.pop sim (v.exposed l (ns_std _)) (w.exposed l) _ eq t.base t.pop).near
    (h.geo.driftless l v)

theorem land_passive (sim : z.Simulcast l J K) (eq : ∀ Z, K (R.C.insert s Z) = K Z)
    (b : NS p) :
    (K (R.land l p)).val ≤ₐ[gS.v] (J (R.bow p)).val := by
  obtain ⟨_,v,_⟩ := h.played
  have k : K (R.land l p) ≤ K (z.onto l (R.bow p)) :=
    (sim.2.choose_spec.symm.passive _).trans_eq (eq _)
  rtrop only [k,sim.value (v.exposed_bow l b)]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise.Presto
