module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sale
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funding

/-!
# Tender with a bound through a point
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
  {A : Scene L} {m : Seal.Mode} {V : Venue M} {p : Route ι κ}
  {g : A.seed.Rep V.C.Obj} {q : V.C.Obj → ℂ}
  {y : (A.sec m).C.Obj → ℂ} {z : ι → ℂ}
  [BookLaw] [Price.InitialAPI]

theorem Lab.Venue.License.late_at (v : V.License L p)
    (hz : z ∈ L.ctube) (h : V.Through (p z) q) :
    (V.defer L p).Through z (V.late L p q) := by
  obtain ⟨k,b⟩ := h.bound
  have h := h.at_base v hz
  exact ⟨(v.late h).isCharge, _, h.late_funds v.stock hz b⟩

theorem Scene.Tender.through_at (f : A.Tender m V p g q y)
    (a : (A.sec m).Staffed) (v : V.License L p)
    (hz : z ∈ L.ctube) (h : V.Through (p z) q) :
    (A.sec m).Through z y := by
  obtain ⟨_, _, t, rfl⟩ := f
  exact (v.late_at hz h).collect_quotes (Venue.Leg.of_shows a v.staffed t.shows hz)

end OAI.NumberTheory.Langlands.LatticeModifications
