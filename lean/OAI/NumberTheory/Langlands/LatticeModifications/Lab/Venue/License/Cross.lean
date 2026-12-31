module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.BUP.Send

/-!
# Carrying an arrow across deferral
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open DG Filter CategoryTheory

variable [BookLaw] [Price.InitialAPI]
  {ι κ : Type} {L : Lab ι} {M : Lab κ} {V W : Venue M}
  {p : Route ι κ} {J : V.C ⟶ W.C} {r : ℝ}

set_option backward.isDefEq.lazyProjDelta false

/-- Showing arrows stay showing when both venues are deferred along the same path. -/
theorem License.cross (v : V.License L p) (w : W.License L p)
    (j : ∀ ⦃z⦄, z ∈ M.tube → J.Shows (V.P.price z) (W.P.price z) r) :
    ∃ H : (V.defer L p).C ⟶ (W.defer L p).C,
      (∀ ⦃z⦄, z ∈ L.tube →
        H.Shows ((V.defer L p).P.price z) ((W.defer L p).P.price z) r) ∧
      V.delay L p ≫ H = J ≫ W.delay L p := by
  let X := V.deferCat L p
  let Y := W.deferCat L p
  have x := v.stock.inPrint
  have y := w.stock.inPrint
  have leg := (Leg.of_shows v.toStaffed w.toStaffed j).restrict v.safe
  have send {z} (hz : z ∈ L.ctube) : X.Send Y id (fun _ => J) z z r :=
    .of_quotes (t := fun _ => r) tendsto_id leg.pos tendsto_const_nhds
      (Eventually.of_forall fun _ => mul_comm 1 r) (Eventually.of_forall fun _ => leg hz)
  have hz := L.tube_subset_ctube L.base_mem
  have via := (send hz).via x y hz L.base_mem
    (.of_sends (c := 0) tendsto_id (Eventually.of_forall fun _ => (j M.base_mem).sends))
  exact ⟨_, Leg.shows (fun _ h => (send h).quotes x y h h via) v.staffed w.staffed,
    (via.after (V.exec_delay L p)).unique (by
      refine Eq.mp (congrArg (fun t => Y.bup.Exec t _) ?_) ((W.exec_delay L p).pre J)
      funext _
      exact (Category.comp_id J).trans (Category.id_comp J).symm)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
