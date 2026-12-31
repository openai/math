module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sale
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Shuttle
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready.PayoutLift

/-!
# Redeeming a ticket

A ticket may be redeemed in any complete realization (and vice versa).
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready
open CategoryTheory DG Lab

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
  {A : Scene L} {m : Seal.Mode} {V : Venue M} {W : Venue L} {p : Route ι κ}
  {F : V.C ⟶ W.C} {s : ℝ}
  [BookLaw] [Price.InitialAPI]

private theorem targets
    (v : V.License L p) (w : W.Staffed) (f : V.Leg W L p (.id ι) F s)
    (g : A.seed.Rep V.C.Obj) :
    Nonempty ((g.post (V.delay L p).h).post (V.shuttle W p F).h ≅
      (g.post F.h).post (W.delay L (.id ι)).h) :=
  by
    have i := F.hComp (W.delay L (.id ι))
    rw [← f.delay_shuttle v w] at i
    exact ⟨(g.postIso ((V.delay L p).hComp (V.shuttle W p F))).symm ≪≫ g.postIso i⟩

variable [SealLaw] (a : A.Ready) (v : V.License L p) (w : W.Staffed)
    (c : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (W.P.price z))
    (f : V.Leg W L p (.id ι) F s) {g : A.seed.Rep V.C.Obj}
include a v w c f

theorem soldAt_exchange {r} :
    A.SoldAt m V p g r ↔
      ∃ G, A.At m W.P.price (g.post F.h) (r*s) G := by
  rw [a.exists_post c (w.here.seats _) (w.here.leg.shows w w.here.staffed) (.refl _), mul_one]
  exact a.exists_post (v.seats _) (w.here.seats _) (f.shows_shuttle v w) (targets v w f g).some

theorem tender_exchange {y} (h : W.Through L.base y) {z} :
    A.Tender m V p g (F.collect s y) z ↔
      A.Payout m W (g.post F.h) y z := by
  rw [a.payout_post c (w.here.seats _) (w.here.leg.shows w w.here.staffed)
    (w.here.late h).isCharge (w.here.collect h) (.refl _)]
  exact a.payout_post (v.seats _) (w.here.seats _) (f.shows_shuttle v w)
    (w.here.late h).isCharge (f.collect_shuttle v w h) (targets v w f g).some

end OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready
