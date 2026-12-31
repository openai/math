module

public import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.QuotesUtil

/-!
# Clean series

Unscaled sibling of `Catalog.Prices`, giving the stronger
approximation through actual prices in the tube.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab

open _root_.Filter Topology

namespace Chart

open Langlands

variable {ι : Type} {L : Lab ι} {C : TriCat.{0}} (A : L.Chart C) (d : ℕ) (w : ι → ℂ)

private def data : DelayData C where
  base := A.price L.base
  K := Chart.vertK d
  mass X := (A.fare w X).m
  Z X := (A.fare w X).Z
  r t X := (A.fare w X).r t

variable {A d w} [Price.InitialAPI]

private theorem Bench.approxTube (l : A.Bench d) (hw : w ∈ L.ctube)
    {q : Price C → Prop} (h : ∀ z ∈ L.tube, q (A.price z)) :
    (data A d w).Approx q := by
  let v (t : ℝ) := w + t • L.base
  let p t := A.price (v t)
  have fits (t) (ht : 0 < t) (hv : v t ∈ L.tube) : (data A d w).Fits (p t) := by
    have r (X) : Fare.Rise (vertK d) (A.fare w X) ((p t).fare X) := by
      unfold p
      rw [← l.fare_eq hv]
      simpa only [v, base,map_smul] using l.fare_rise hw (L.unit_pos.nn.smul ht.le) X

    refine ⟨(l.disp L.base_mem hv).mono ?_, fun X => (r X).le,
      fun X => (le_add_of_nonneg_right (abs_nonneg _)).trans ((r X).stamp 0),
      fun t X => (le_add_of_nonneg_left (norm_nonneg _)).trans ((r X).stamp t)⟩
    change (4:ℝ) * d ≤ vertK d
    unfold vertK
    linarith
  intro S hS ε hε
  have a : Tendsto v (𝓝[>] 0) (𝓝[L.tube] w) := tendsto_lift hw L.base_mem
  have c : ∀ᶠ t in 𝓝[>] 0, ∀ X ∈ S, (p t).mass X ≤ (data A d w).mass X + ε :=
    (eventually_all_finite hS).mpr fun X _ =>
      ((l.tendsto_fare hw X).comp a).fare_m.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
  obtain ⟨t, ⟨tc,tv⟩, ht⟩ := ((c.and (tendsto_nhdsWithin_iff.mp a).2).and
    eventually_mem_nhdsWithin).exists
  exact ⟨_,h _ tv,fits _ ht tv,tc⟩

end Chart

namespace Catalog.Stock

public theorem clean {ι I : Type} {L : Lab ι} {U : UFrame I} {B : Catalog U L}
    [Price.InitialAPI] {d : ℕ} (b : B.Stock d) (sc : ∀ᶠ i in U.f, B.scale i = 1)
    {z} (hz : z ∈ L.ctube) :
    ∃ s, B.OffersSeries z s ∧
      ∀ᶠ i in U.f, ∀ q, (∀ w ∈ (B.M i).tube, q ((B.A i).P.price w)) → (s.d i).Approx q := by
  classical
  let p (i) : DelayedPrice (B.C i).triCat :=
    if l : B.Lot d i then
      ⟨Chart.data (B.A i).P d (B.path i z),
        show 0 ≤ Chart.vertK d by unfold Chart.vertK; positivity,
        l.bench.approxTube (l.safe.maps_closed hz) (fun _ _ => trivial)⟩
    else
      (B.basePrice i).delay
  have k : ∀ᶠ i in U.f, (p i).K ≤ Chart.vertK d := by
    filter_upwards [b.lot] with i l
    unfold p; rw [dite_eq_left l]; exact le_rfl
  refine ⟨⟨p,_,k⟩,⟨?_,0,?_⟩,?_⟩
  · filter_upwards [b.lot,sc] with i l e X
    change _ = lateFare (p i) X
    unfold p; rw [dite_eq_left l,bid,e,one_smul]
    rfl
  · filter_upwards [b.lot] with i l
    change (B.basePrice i).Disp (p i).base 0
    unfold p; rw [dite_eq_left l]
    exact Price.Disp.refl _
  · filter_upwards [b.lot] with i l q hq
    change (p i).Approx q
    unfold p; rw [dite_eq_left l]
    exact l.bench.approxTube (l.safe.maps_closed hz) hq

end Catalog.Stock
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
