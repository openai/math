/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Backpost.Send
public import OAI.NumberTheory.RankCircuits.Backpost.Chain
public import OAI.NumberTheory.RankCircuits.Tunnel.Turnstile
public import OAI.NumberTheory.RankCircuits.VF.Poolpt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits

open Square Igneous NSA Growth HX VF Tunnel ScaleSeq Backpost

set_option synthInstance.maxSize 4096

variable [PlaceAPI] [Rails]
  {z : Archive} {o : Output z} {s t : Slot}

namespace Archive

/-- Track from a main slot to Pool. -/
def post (z : Archive) (gt : t.Good gS) (l : Low s) :
    Arena.Track (z.stageView t) (z.Pool s) :=
  ((Wrap.main gt).tube z).symm.hop (z.roofTube l).toTrack

variable (z) {A : ActorMat z.E} (h : Varnish z.E A)
include h

omit [PlaceAPI] [Rails] in
theorem main_couples (gt : t.Good gS) :
    ((Wrap.main gt).tube z).Couples (z.stageOp hiSlot A) (z.stageOp t A) :=
  (Wrap.main gt).couples_ver z (by trop [z.varnish_price h])
    (z.stagePilot_hom (by trop) h) (z.stagePilot_hom (by trop) h)

variable {gt : t.Good gS} {l : Low s} {x : (z.stageView t).Pt} {y : (z.Pool s).Pt}

theorem post_act (p : (z.post gt l).Link x y) :
    (z.post gt l).Link (z.stageOp t A x) (z.poolAct s A y) :=
  Arena.Tube.hop_couples (main_couples z h gt).symm (z.roofTube_varnish l h) p

/-- Pulse-energy cut equality. Does not require compactness on Pool side. -/
theorem post_cut (p : (z.post gt l).Link x y) {r : gS.R} (hr : 0 ≤ r) (b) :
    (∀ u, b ≤ r * (z.stageOp t A u).owe u 0 + (u.d x)^2/2) ↔
    (∀ v, b ≤ r * (z.poolAct s A v).owe v 0 + (v.d y)^2/2) :=
  Arena.Tube.hop_cut (main_couples z h gt).symm (z.roofTube_varnish l h) p hr b

end Archive

namespace VF.Dawn

variable [SQ.Passage] (d : Dawn o)
include d

theorem roof (l : Low s) :
    (z.roofTube l).Ticket (o.Ypt hiSlot) (o.Poolpt s) (gS.res (Q 4400)) := by
  refine (z.roofTube_ticket l).mpr ⟨_, d.Ypt _, d.Poolpt_high l, ?_⟩
  have c : highCost z (o.Y hiSlot) ≤ z.main.G.res (Q 4400) := d.charge_bound (z.hReg l)
  rtrop

theorem local_ticket (l : Low s) :
    (z.localTube l).Ticket (o.Ypt s) (o.Poolpt s) (gS.res (Q 4400)) := by
  refine (z.localTube_ticket l).mpr ⟨_, d.Ypt _, d.Poolpt_low _, ?_⟩
  have c : lowCost z s (o.Y s) ≤ z.main.G.res (Q 4400) := d.charge_bound (z.lReg l)
  rtrop

theorem post (gt : t.Good gS) (l : Low s) :
    (z.post gt l).Link (o.Ypt t) (o.Poolpt s) :=
  (Wrap.main_link d gt).flip.hop (d.roof l)

end VF.Dawn
end OAI.NumberTheory.RankCircuits
