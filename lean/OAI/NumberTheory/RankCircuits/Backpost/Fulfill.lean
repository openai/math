/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Backpost.Post
public import OAI.NumberTheory.RankCircuits.VF.Producer

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits

open Square Igneous NSA Growth HX VF Tunnel ScaleSeq

set_option synthInstance.maxSize 4096

namespace Backpost

/-- Raw square read in vol-normalized view. -/
theorem normsq {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : (C.views g).Obj}
    {X Y} {x y} (h : V.Projects X x) (k : V.Projects Y y)
    (v : V.carrier.volumeUnit = V.unit) :
    ((X.nd Y)^2).val =ₐ[g.v] ((x.d y)^2).val := by
  rw [X.nd_sq, X.d_sq_pair,v,x.d_sq_pair]
  have q := ((h.pair h).add (k.pair k)).sub ((h.pair k).add (h.pair k))
  rw [← two_mul,← two_mul] at q
  exact V.reads_iff.mp q

end Backpost

namespace VF

variable [PlaceAPI] [Rails]
  {z : Archive} {s : Slot} {o : Output z}
  {X : (z.main.X hiSlot).Flag} {x : (z.Pool s).Pt}
  (l : Low s)
  (p : (z.Pool s).Projects ((z.main.poolHigh s hiSlot).map X) x)
include p

/-- Raw competitor in the innovation problem matches value. -/
theorem competitor (box : x.box (gS.res amplitude)) :
    ∃ T : (z.main.X s).Flag, T.box amplitude ∧
      (outlook z s X T).val ≤ₐ[gS.v] ((z.localTube l).symm.envelope.D x).val := by
  obtain ⟨T,_,q,t,u⟩ := (Rails.good (z.lReg l)).clipped
    ((z.localTube l).symm.ticket x) (a := amplitude) (by trop) (by trop)
  rw [((z.localTube l).symm.envelope.box box).clip] at q
  change (z.Pool s).Projects ((z.main.poolLow s hiSlot).map T) _ at q
  rw [Region.bar_charge] at u
  change (lowCost z s T).val ≤ₐ[gS.v] _ at u
  exact ⟨T,t,by unfold outlook; rw [Arena.Envelope.D_eq]; rtrop only [u,Backpost.normsq q p rfl]⟩

/-- Converse, via the forecast. -/
theorem Forecast.arrives {F} (f : Forecast X o s F)
    (box : x.box (gS.res amplitude)) :
    ∃ u v c, (z.stageView s).Projects F u ∧ (z.localTube l).Ticket u v c ∧
      mist.Tiny (((z.localTube l).symm.envelope.P x).d v).val := by
  obtain ⟨T,b,c⟩ := competitor l p box
  have e : (outlook z s X F).val ≤ₐ[mist.v] ((z.localTube l).symm.envelope.D x).val := by
    rtrop [f.optimal T b]
  have fits := (dial_box f.onDial).fits (g := gS) (by trop)
  obtain ⟨u,h⟩ : ∃ u, (z.stageView s).Projects F u :=
    ⟨_,(z.stageView s).projects_project _ fits⟩
  obtain ⟨v,k⟩ : ∃ v, (z.Pool s).Projects ((z.main.poolLow s hiSlot).map F) v :=
    ⟨_,(z.Pool s).projects_project _ (fits.map _)⟩
  have d := Backpost.normsq k p rfl
  unfold outlook at e
  have m : gS.Mod (lowCost z s F) := by rtrop [z.lowCost_floor l fits]
  have t : (z.localTube l).Ticket u v (gS.res (lowCost z s F)) :=
    (z.localTube_ticket l).mpr ⟨F,h,k,by rtrop⟩
  exact ⟨u,v,_,h,t,by rtrop [(z.localTube l).symm.gap x t]⟩

/-- VF production fulfills the Pool-side envelope up through mist. -/
theorem Produced.pool_near [SQ.Passage] (d : Produced X o) (bx : X.box amplitude) :
    mist.Tiny ((o.Poolpt s).d ((z.localTube l).symm.envelope.P x)).val := by
  obtain ⟨F,f⟩ := d.forecast l
  obtain ⟨u,v,c,h,t,n⟩ := f.arrives l p (p.box (by rtrop) (bx.map _))
  have q : mist.Tiny (v.d (o.Poolpt s)).val := by
    rw [← t.d (d.local_ticket l)]
    rtrop [Backpost.normsq h (d.Ypt _) rfl,f.near]
  rw [Arena.Pt.d_comm]
  rtrop [Arena.Pt.d_triangle ((z.localTube l).symm.envelope.P x) v (o.Poolpt s),
    Arena.Pt.d_nonneg ((z.localTube l).symm.envelope.P x) (o.Poolpt s)]

end VF
end OAI.NumberTheory.RankCircuits
