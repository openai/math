module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BenchEuler
public import OAI.NumberTheory.Langlands.Euler.Limit
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Book Euler limit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open _root_.Filter Topology Euler
open scoped CoeffNorm


namespace Catalog

open Langlands

variable {I ι : Type} {U : UFrame I} {L : Lab ι} (B : Catalog U L) [Finite ι]

/-- Polynomial on Book labels from one component. -/
def piece (i) (X : (B.C i).Obj) : MvPolynomial ι ℂ :=
  (B.scale i : ℂ) • (B.path i).pull ((B.A i).P.χ X)

variable {B} {d : ℕ} {i : I}

theorem Lot.piece_degree (l : B.Lot d i) (X) : (B.piece i X).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_smul_le ..).trans ((Route.degree_pull ..).trans (l.bench.degree X))

theorem Lot.eval_piece (l : B.Lot d i) {z} (hz : z ∈ L.ctube) (X) :
    MvPolynomial.eval (-z) (B.piece i X) = (B.bid z i X).Z := by
  rw [piece, eval_smul, Route.eval_pull, ← l.bench.fare_Z (l.safe.maps_closed hz)]
  rfl

theorem InPrint.χ [BookLaw] {P} (h : B.InPrint d P) (X : (B.K P).pre.Obj) :
    Tendsto (fun i => B.piece i (X.1 i)) U.f (𝓝 ((B.print P).P.χ ((B.K P).ob X))) := by
  refine L.determining_neg_tube.tendsto (h.stock.lot.mono fun _ l => l.piece_degree _) ?_
  rintro x hx
  have e := L.tube_subset_ctube hx
  rw [← neg_neg x, ← h.bench.fare_Z e]
  exact (h.fare e X).fare_Z.congr' (h.stock.lot.mono fun _ l => (l.eval_piece e _).symm)

end Catalog
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
