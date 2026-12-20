/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Tunnel.Toll
public import OAI.NumberTheory.RankCircuits.Tunnel.Witness
public import OAI.NumberTheory.RankCircuits.Crystal.Motorway

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Archive
open NSA Growth Igneous Square HX VF Tunnel ScaleSeq
set_option synthInstance.maxSize 4096
variable [PlaceAPI] [Rails]
variable (z : Archive) {s : Slot}

variable (l : Low s)

theorem roofTube_couples' (i : (z.main.X hiSlot).Aut) (w : z.main.Cabs)
    (t : ∀ p, z.Stop s p → z.main.Tether hiSlot p i w)
    (cost : ∀ {X}, X.Fits gS →
      highCost z (i.move X) =ₐ[z.main.G.res gS.v] highCost z X) :
    (z.roofTube l).Couples (z.High.act i) (z.poolDrive s w.hiToLo) := by
  refine Bar.couples (Rails.good (z.hReg l)) i _ (z.main.poolHigh_tether (z.stop_unram l) t) ?_
  intro X h
  rw [Region.bar_charge,Region.bar_charge]
  exact cost h

theorem roofTube_couples (i : (z.main.X hiSlot).Aut) (w : z.main.Cabs)
    (t : ∀ p, z.Stop s p → z.main.Tether hiSlot p i w)
    (free : ∀ u, (z.hReg l).expense (i.image u) =ₐ[z.main.G.res gS.v] (z.hReg l).expense u) :
    (z.roofTube l).Couples (z.High.act i) (z.poolDrive s w.hiToLo) := by
  refine z.roofTube_couples' l i w t (fun h => ?_)
  have a := (z.hReg l).bar.cost_of i free h
  rw [Region.bar_charge,Region.bar_charge] at a
  exact a

theorem localTube_couples' (i : (z.main.X s).Aut) (w : z.main.Cabs)
    (t : ∀ p, z.Stop s p → z.main.Tether s p i w)
    (cost : ∀ {X}, X.Fits gS →
      lowCost z s (i.move X) =ₐ[z.main.G.res gS.v] lowCost z s X) :
    (z.localTube l).Couples ((z.stageView s).act i) (z.poolDrive s w) := by
  refine Bar.couples (Rails.good (z.lReg l)) i _ (z.main.poolLow_tether (z.stop_unram l) t) ?_
  intro X h
  rw [Region.bar_charge,Region.bar_charge]
  exact cost h

theorem localTube_couples (i : (z.main.X s).Aut) (w : z.main.Cabs)
    (t : ∀ p, z.Stop s p → z.main.Tether s p i w)
    (free : ∀ u, (z.lReg l).expense (i.image u) =ₐ[z.main.G.res gS.v] (z.lReg l).expense u) :
    (z.localTube l).Couples ((z.stageView s).act i) (z.poolDrive s w) := by
  refine z.localTube_couples' l i w t (fun h => ?_)
  have a := (z.lReg l).bar.cost_of i free h
  rw [Region.bar_charge,Region.bar_charge] at a
  exact a

omit [PlaceAPI] [Rails] in
theorem tune_hear {P} (h : z.Tune P) :
    z.main.OK (z.k.strand _ P) ∧ z.main.ht (z.k.strand _ P) ≤ 1 ∧
      z.main.Cheap (z.k.strand _ P) := by
  let M : z.main.mat := z.k.strand _ P
  have ok : z.main.OK M := (z.k.clones_strand ..).ok h.1
  have e : NF.ht M ≤ NF.ht P := (z.k.clones_strand ..).ht P
  have ht : z.main.ht M ≤ 1 := by
    unfold Params.ht; exact (div_le_div_of_nonneg_right e (by trop)).trans h.2
  exact ⟨ok,ht,by change z.main.Cheap M; trop [z.main.price_le ok]⟩

variable {A : ActorMat z.E} (h : Varnish z.E A)
include h

omit [PlaceAPI] [Rails] in
theorem varnish_price :
    z.main.price (z.mainActor A) ≺ₐ[gS.v] wickRatio := by
  have w := (h.1.clone z.mainActor_clone).price
  unfold Params.price; trop [NF.price_nonneg (z.mainActor A)]

omit [PlaceAPI] [Rails] h in
private theorem varnish_hilo :
    (Cab.vert (z.mainActor A)).hiToLo = Cab.vert (z.mainActor A) := by standardize; rfl

include l in
omit [Rails] in
private theorem varnish_tether {t} (v : z.main.Live t) :
    ∀ p, z.Stop s p → z.main.Tether t p (z.stagePilot t A) (Cab.vert (z.mainActor A)) :=
  fun p hp => z.tether_stagePilot v (z.main.hits_has hp) (z.stop_unram l p hp)
    (z.stop_harbor l hp) h

private theorem varnish_free {a} (r : Region z a) (v : z.main.Live r.slot) :
    ∀ u, r.expense ((z.stagePilot r.slot A).image u) =ₐ[z.main.G.res gS.v] r.expense u :=
  Rails.cheap r (z.varnish_price h) (z.stagePilot_hom v h)

theorem roofTube_varnish :
    (z.roofTube l).Couples (z.stageOp hiSlot A) (z.poolAct s A) := by
  have v : z.main.Live hiSlot := by trop
  rw [poolAct,← z.varnish_hilo]
  exact z.roofTube_couples l _ _ (z.varnish_tether l h v)
    (z.varnish_free h (z.hReg l) v)

theorem express_varnish :
    (z.express l).Couples (z.stageOp hiSlot A) (z.poolAct s A) := by
  exact z.roofTube_varnish l h

theorem localTube_varnish :
    (z.localTube l).Couples (z.stageOp s A) (z.poolAct s A) := by
  have v : z.main.Live s := by trop [l.good]
  exact z.localTube_couples l _ _ (z.varnish_tether l h v)
    (z.varnish_free h (z.lReg l) v)

end OAI.NumberTheory.RankCircuits.Archive
