module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.BUP.Via
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.BUP.Send
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# The delay shuttle

To connect the deferred venue of V to another realization W of the face fares,
use a second deferral (on W) with **target quotes on the open tube**; then `coarse`
bounds the phase shift required to transport between the BUPs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open CategoryTheory DG _root_.Filter Topology

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}

def shuttle (V : Venue M) (W : Venue L) (p : Route ι κ) (G : V.C ⟶ W.C) :
    (V.defer L p).C ⟶ (W.defer L (.id ι)).C :=
  (V.deferCat L p).bup.send (W.deferCat L (.id ι)).bup id fun _ => G

namespace Leg

variable {V : Venue M} {W : Venue L} {p : Route ι κ} {G : V.C ⟶ W.C} {r : ℝ}
  (g : V.Leg W L p (.id ι) G r)
include g

private theorem post {z} (hz : z ∈ L.ctube) :
    (V.deferCat L p).Send (W.deferCat L (.id ι)) id (fun _ => G) z z r := by
  refine Catalog.Send.of_quotes (t := fun _ => r)
    tendsto_id g.pos tendsto_const_nhds (Eventually.of_forall fun _ => ?_)
    (Eventually.of_forall fun _ => g hz)
  exact mul_comm 1 r

variable [BookLaw] [Price.InitialAPI] (v : V.License L p) (w : W.Staffed)
include v w

theorem via :
    (V.deferCat L p).bup.Via (W.deferCat L (.id ι)).bup id (fun _ => G) (V.shuttle W p G) := by
  have hz := L.tube_subset_ctube L.base_mem
  apply (g.post hz).via v.stock.inPrint w.here.stock.inPrint hz L.base_mem
  exact Catalog.SendBand.of_sends tendsto_id (Eventually.of_forall fun _ =>
    g.base.coarse v.bench w.bench (v.safe.maps_closed hz) L.base_mem M.base_mem L.base_mem)

theorem delay_shuttle : V.delay L p ≫ V.shuttle W p G = G ≫ W.delay L (.id ι) := by
  apply ((g.via v w).after (V.exec_delay L p)).unique
  refine Eq.ndrec ((W.exec_delay L (.id ι)).pre G)
    (motive := fun f => (W.deferCat L (.id ι)).bup.Exec f _) (funext fun j => ?_)
  exact (Category.comp_id G).trans (Category.id_comp G).symm

theorem shuttle :
    (V.defer L p).Leg (W.defer L (.id ι)) L (.id ι) (.id ι) (V.shuttle W p G) r :=
  fun _ hz =>
    (g.post hz).quotes v.stock.inPrint w.here.stock.inPrint hz hz (g.via v w)

theorem shows_shuttle :
    ∀ ⦃z⦄, z ∈ L.tube → (V.shuttle W p G).Shows
      ((V.defer L p).P.price z) ((W.defer L (.id ι)).P.price z) r :=
  (g.shuttle v w).shows v.staffed w.here.staffed

theorem collect_shuttle {y} (h : W.Through L.base y) :
    (V.shuttle W p G).collect r (W.late L (.id ι) y) = V.late L p (G.collect r y) :=
  (g.via v w).collect v.stock.inPrint.valid w.here.stock.inPrint.valid
    ((g.through h).defer.summable v.stock.inPrint)
    ((show W.Through ((Route.id ι) L.base) y from h).defer.summable w.here.stock.inPrint)
    tendsto_id g.pos.ne' tendsto_const_nhds
    (Eventually.of_forall fun _ => (G.collect_eq_iff _ _ g.pos.ne').mp rfl)

end Leg
end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
