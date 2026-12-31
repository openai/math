module

public import OAI.NumberTheory.Langlands.LatticeModifications.PaymentPoints
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Redeeming tickets on admitted faces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Scene

open CategoryTheory DG Lab

variable {ι κ : Type} {L : Lab ι} {M : Lab κ} {A : Scene L} {V : Venue M}
variable {m : Seal.Mode} {p : Route ι κ} {g : A.seed.Rep V.C.Obj} {r : ℝ}
variable [BookLaw] [SealLaw]

theorem SoldAt.points (s : A.SoldAt m V p g r)
    (h : A.Ready) (a : (A.sec m).Staffed)
    (k : V.Seated m) (v : V.Staffed) (hp : V.P.Admits L p) :
    A.Points m V p g r (A.enter m V p g) := by
  have := a.finite
  have j := v.license hp.safe
  have e := Route.enters_id L
  obtain ⟨F,f⟩ := s
  refine (h.points_lift k a.bench v.bench hp (j.seats _) j.staffed.bench
    (Chart.admits _ e) (G := V.delay L p) (s := 1)
    (fun _ hz => j.leg (L.tube_subset_ctube hz)) (F := F) ?_).1
  rw [mul_one]
  exact (Points.iff_at a.bench j.staffed.bench e).mpr f

end Scene

end OAI.NumberTheory.Langlands.LatticeModifications
