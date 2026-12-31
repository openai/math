module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.FareUtil
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Equivalence of pressing conditions at different positions
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open _root_.Filter Topology DG


namespace Catalog

variable {I ι : Type} {U : UFrame I} {L : Lab ι} {B : Catalog U L} {d : ℕ} {P : Press B.C}
  {X : ∀ i, (B.C i).Obj} {z w : ι → ℂ} [Price.InitialAPI]

omit [Price.InitialAPI] in
theorem Lot.basic {i : I} (h : B.Lot d i) (hz : z ∈ L.ctube) (x) : (B.bid z i x).Basic :=
  (h.bench.fare_basic (h.safe.maps_closed hz) x).smul h.pos.le

theorem Stock.compare (h : B.Stock d) (hz : z ∈ L.tube) (hw : w ∈ L.ctube) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ i in U.f, ∀ x, (B.bid w i x).m ≤ k * (B.bid z i x).m := by
  obtain ⟨s, hs, a⟩ := (mem_tube.mp hz).exists_fitsC (w-z)
  refine ⟨Real.exp (6*d*(1+s)), Real.exp_pos _, ?_⟩
  filter_upwards [h.lot] with i l x
  have b := l.safe.fitsC_im a hs.le
  rw [Route.lin_sub] at b
  unfold bid
  rw [Fare.smul_m, Fare.smul_m, mul_left_comm _ (B.scale i)]
  exact mul_le_mul_of_nonneg_left (l.bench.fare_cost
    (l.safe.maps_closed (L.tube_subset_ctube hz)) (l.safe.maps_closed hw) hs.le b x) l.pos.le

theorem Bulk.change (x : B.Bulk z X) (h : B.Stock d) (hz : z ∈ L.tube) (hw : w ∈ L.ctube) :
    B.Bulk w X := by
  obtain ⟨k,k0,a⟩ := h.compare hz hw
  obtain ⟨c,b⟩ := x.mass
  exact ⟨x.band, k*c, (a.and b).mono fun i p =>
    (p.1 (X i)).trans (mul_le_mul_of_nonneg_left p.2 k0.le)⟩

theorem Neg.change (x : B.Neg z X) (h : B.Stock d) (hz : z ∈ L.tube) (hw : w ∈ L.ctube) :
    B.Neg w X := by
  obtain ⟨k,_,a⟩ := h.compare hz hw
  refine squeeze_zero' (h.lot.mono fun _ l => (l.basic hw _).nonneg)
    (a.mono fun i e => e (X i)) ?_
  simpa using Tendsto.const_mul k x

namespace InPrint

variable (h : B.InPrint d P)
include h

theorem toBulk (hz : z ∈ L.ctube) (x : P.Bulk X) : B.Bulk z X :=
  ((h.accepts.bulk X).mp x).change h.stock L.base_mem hz

theorem bulk (hz : z ∈ L.tube) : P.Bulk X ↔ B.Bulk z X :=
  ⟨h.toBulk (L.tube_subset_ctube hz), fun x => (h.accepts.bulk X).mpr
    (x.change h.stock hz (L.tube_subset_ctube L.base_mem))⟩

theorem toNeg (hz : z ∈ L.ctube) (x : P.Bulk X) (n : P.Neg X) : B.Neg z X :=
  ((h.accepts.neg X x).mp n).change h.stock L.base_mem hz

theorem neg (hz : z ∈ L.tube) (x : P.Bulk X) : P.Neg X ↔ B.Neg z X :=
  ⟨h.toNeg (L.tube_subset_ctube hz) x, fun n => (h.accepts.neg X x).mpr
    (n.change h.stock hz (L.tube_subset_ctube L.base_mem))⟩

end InPrint
end Catalog
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
