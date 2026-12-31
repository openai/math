module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.InPrint
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Ultraproduct fares of a Catalog

For a pre-object we form its pointwise fare even on the closed tube,
before constructing the Book price family in the interior. Vertical
rise/delta estimates and one-sided vertical continuity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog

open _root_.Filter Topology

variable {I ι : Type} {U : UFrame I} {L : Lab ι}
  (B : Catalog U L) (P : Press B.C)

def bidLimit (z : ι → ℂ) (X : (B.K P).pre.Obj) : Fare :=
  limUnder U.f fun i => B.bid z i (X.1 i)

/-- Intermediate conclusion, price realization in the interior. -/
structure Issued (d : ℕ) (P : Press B.C) : Prop where
  printed : B.InPrint d P
  valid : (B.K P).Valid
  complete {z} : z ∈ L.tube → (B.bookPrice P z).Complete
  eq {z} : z ∈ L.tube → ∀ X : (B.K P).pre.Obj,
    (B.bookPrice P z).fare ((B.K P).ob X) = B.bidLimit P z X

variable {B P} {d : ℕ} {z : ι → ℂ} {y : ι → ℝ}

namespace InPrint

open Langlands

variable [Price.InitialAPI] (h : B.InPrint d P)

include h

theorem tendsto_bid (hz : z ∈ L.ctube) (X : (B.K P).pre.Obj) :
    Tendsto (fun i => B.bid z i (X.1 i)) U.f (𝓝 (B.bidLimit P z X)) := by
  obtain ⟨k, hk⟩ := (h.toBulk hz X.2).mass
  obtain ⟨S, c, m⟩ := Fare.compact_cage k
  let f := fun i => B.bid z i (X.1 i)
  have mem : ∀ᶠ i in U.f, f i ∈ S := by
    filter_upwards [h.stock.lot, hk] with i l hi
    exact m _ (l.basic hz _) hi
  obtain ⟨x, -, t⟩ := c.ultrafilter_le_nhds' (U.ultra.map f) mem
  have t : Tendsto f U.f (𝓝 x) := t
  unfold bidLimit
  exact tendsto_nhds_limUnder ⟨x, t⟩

theorem bid_rise (hz : z ∈ L.ctube) (hy : L.NN y) (X) :
    Fare.Rise (Chart.vertK d) (B.bidLimit P z X) (B.bidLimit P (z + ic y) X) := by
  apply Fare.rise_lim (h.tendsto_bid hz X) (h.tendsto_bid
    (add_mem_ctube hz (by simpa [mem_ctube])) X)
  filter_upwards [h.stock.lot] with i l
  rw [bid, bid, Route.move, Route.lin_ic]
  exact (l.bench.fare_rise (l.safe.maps_closed hz) (l.safe.nn hy) _).smul l.pos.le

theorem bid_delta (hz : z ∈ L.ctube) (hy : L.NN y) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (X) :
    (B.bidLimit P (z + t • ic y) X).m - (B.bidLimit P z X).m ≤
      Chart.vertK d * t * (B.bidLimit P (z + ic y) X).m := by
  have uy : z + ic y ∈ L.ctube := add_mem_ctube hz (by simpa [mem_ctube])
  have ty : z + t • ic y ∈ L.ctube := add_mem_ctube hz (by simpa [mem_ctube] using hy.smul ht.1)
  apply le_of_tendsto_of_tendsto ((h.tendsto_bid ty X).fare_m.sub (h.tendsto_bid hz X).fare_m)
    ((h.tendsto_bid uy X).fare_m.const_mul _)
  filter_upwards [h.stock.lot] with i l
  rw [bid, bid, bid, Route.move, Route.move, LinearMap.map_smul_of_tower, Route.lin_ic,
    Fare.smul_m, Fare.smul_m, Fare.smul_m, ← mul_sub, mul_left_comm _ (B.scale i)]
  exact mul_le_mul_of_nonneg_left (l.bench.fare_delta (l.safe.maps_closed hz)
    (l.safe.nn hy) ht _) l.pos.le

theorem bid_right (hz : z ∈ L.ctube) (hy : L.NN y) (X) :
    Tendsto (fun t : ℝ => B.bidLimit P (z + t • ic y) X) (𝓝[>] 0) (𝓝 (B.bidLimit P z X)) := by
  apply Fare.tendsto_of_rise_delta (K := Chart.vertK d)
    (δ := fun t => Chart.vertK d * t * (B.bidLimit P (z + ic y) X).m)
  · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (ht.const_mul (Chart.vertK d)).mul_const (B.bidLimit P (z + ic y) X).m
  · filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    exact ⟨by simpa using h.bid_rise hz (hy.smul ht.1.le) X,
      h.bid_delta hz hy ⟨ht.1.le, ht.2⟩ X⟩

end InPrint

namespace Issued

variable [Price.InitialAPI] (h : B.Issued d P)
include h

theorem tendsto_bid_price (hz : z ∈ L.tube) (X) :
    Tendsto (fun i => B.bid z i (X.1 i)) U.f
      (𝓝 ((B.bookPrice P z).fare ((B.K P).ob X))) := by
  rw [h.eq hz]
  exact h.printed.tendsto_bid (L.tube_subset_ctube hz) X

theorem rise (hz : z ∈ L.tube) (hy : L.NN y) (X) :
    Fare.Rise (Chart.vertK d) ((B.bookPrice P z).fare X)
      ((B.bookPrice P (z + ic y)).fare X) := by
  have uy : z + ic y ∈ L.tube := add_mem_tube hz (by simpa [mem_ctube])
  obtain ⟨x, ⟨e⟩⟩ := h.valid.exists_rep X
  rw [Price.fare_iso _ e.symm, (B.bookPrice P (z + ic y)).fare_iso e.symm, h.eq hz, h.eq uy]
  exact h.printed.bid_rise (L.tube_subset_ctube hz) hy x

theorem delta (hz : z ∈ L.tube) (hy : L.NN y) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (X) :
    (B.bookPrice P (z + t • ic y)).mass X - (B.bookPrice P z).mass X ≤
      Chart.vertK d * t * (B.bookPrice P (z + ic y)).mass X := by
  have uy : z + ic y ∈ L.tube := add_mem_tube hz (by simpa [mem_ctube])
  have ty : z + t • ic y ∈ L.tube := add_mem_tube hz (by simpa [mem_ctube] using hy.smul ht.1)
  obtain ⟨x, ⟨e⟩⟩ := h.valid.exists_rep X
  have key (w) (hw : w ∈ L.tube) : (B.bookPrice P w).mass X = (B.bidLimit P w x).m := by
    rw [← Price.fare_m, Price.fare_iso _ e.symm, h.eq hw]
  rw [key _ ty, key _ hz, key _ uy]
  exact h.printed.bid_delta (L.tube_subset_ctube hz) hy ht x

theorem success (bench : (B.print P).P.Bench d) : B.Success d P := by
  refine ⟨h.valid, bench, h.complete, ?_⟩
  intro z hz X
  have e : (B.print P).P.fare z ((B.K P).ob X) = B.bidLimit P z X := by
    have t := tendsto_lift hz L.base_mem
    apply tendsto_nhds_unique_of_eventuallyEq ((bench.tendsto_fare hz _).comp t)
      (h.printed.bid_right hz L.unit_pos.nn X)
    filter_upwards [(tendsto_nhdsWithin_iff.mp t).2] with _ hu
    exact h.eq hu X
  rw [e]
  exact h.printed.tendsto_bid hz X

end Issued

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog
