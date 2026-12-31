module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg
import OAI.NumberTheory.Langlands.LatticeModifications.At

/-!
# Uniqueness of compensation via ticket
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene
open CategoryTheory DG Lab

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
  {A : Scene L} {m : Seal.Mode} {V : Venue M} {p : Route ι κ}
  {g g' : A.seed.Rep V.C.Obj} {q : V.C.Obj → ℂ}
  {z z' : (A.sec m).C.Obj → ℂ} {r : ℝ}

theorem SoldAt.of_iso (h : A.SoldAt m V p g r) (i : g ≅ g') :
    A.SoldAt m V p g' r :=
  let ⟨_, f⟩ := h
  ⟨_, f.of_iso (Graph.Rep.isoPost i _)⟩

theorem Sold.of_iso (h : A.Sold m V p g) (i : g ≅ g') :
    A.Sold m V p g' :=
  let ⟨_, t⟩ := h
  ⟨_, t.of_iso i⟩

namespace Tender

theorem payout (h : A.Tender m V p g q z) :
    A.Payout m (V.defer L p) (g.post (V.delay L p).h) (V.late L p q) z := h

theorem of_iso (h : A.Tender m V p g q z) (i : g ≅ g') :
    A.Tender m V p g' q z :=
  h.payout.of_iso (Graph.Rep.isoPost i _)

variable [BookLaw]

theorem _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.License.seats (v : V.License L p) (m : Seal.Mode) :
    ∀ ⦃z⦄, z ∈ L.tube → m.Complete ((V.defer L p).P.price z) :=
  fun _ h => m.complete (v.stock.inPrint.complete h)

variable (h : A.Tender m V p g q z) (a : A.Ready) (v : V.License L p)
    (hq : V.Through (p L.base) q)
include h v hq

theorem isCharge : IsCharge (C := (A.sec m).C.triCat) z :=
  h.payout.isCharge (v.late hq).isCharge

variable (b : (A.sec m).Staffed)
include b

theorem through : (A.sec m).Through L.base z := by
  obtain ⟨_, _, f, rfl⟩ := h
  exact (Venue.Leg.of_shows b v.staffed f.shows).through (v.late hq)

theorem funds {w} (hw : w ∈ L.ctube) {k} (f : V.Funds (p w) k q) :
    (A.sec m).Funds w k z := by
  obtain ⟨_, _, t, rfl⟩ := h
  exact (hq.late_funds v.stock hw f).collect_quotes (Venue.Leg.of_shows b v.staffed t.shows hw)

omit b
variable [SealLaw]
include a

theorem unique (t : A.Tender m V p g q z') : z = z' :=
  h.payout.unique a (v.seats _) (v.late hq).isCharge t.payout

theorem tender_eq : A.tender m V p g q = z :=
  (h.sold.tender q).unique a v hq h

theorem via {F} (f : A.Ticket m V p g r F) :
    F.collect r (V.late L p q) = z :=
  h.payout.via a (v.seats _) (v.late hq).isCharge f

end Tender
end OAI.NumberTheory.Langlands.LatticeModifications.Scene
