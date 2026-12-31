module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.Bid
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.Price.Scale

/-!
# Realizing the Book prices

For a fixed position each lot supplies a delayed price, since vertical
increments give exactly the approximation condition. Hence a series
matching the Book's BUP specification.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog

open Langlands
open _root_.Filter Topology

variable {I ι : Type} {U : UFrame I} {L : Lab ι}
  {B : Catalog U L} {P : Press B.C} {d : ℕ} {i : I} {z : ι → ℂ}

section

variable (B d z i) in
private def data : DelayData (B.C i).triCat where
  base := B.basePrice i
  K := Chart.vertK d
  mass X := (B.bid z i X).m
  Z X := (B.bid z i X).Z
  r t X := (B.bid z i X).r t

private theorem vert_nonneg (d) : 0 ≤ Chart.vertK d := by
  unfold Chart.vertK
  positivity

variable [Price.InitialAPI]

private theorem Lot.approx (l : B.Lot d i) (hz : z ∈ L.ctube) :
    (data B d i z).Approx (fun _ => True) := by
  let w := B.path i z
  have hw := l.safe.maps_closed hz
  let A := (B.A i).P
  let k := B.scale i
  let v (t : ℝ) := w + t • (B.M i).base
  let p (t : ℝ) := (A.price (v t)).scale k 0
  have rise (t : ℝ) (ht : 0 < t) (hv : v t ∈ (B.M i).tube) (X) :
      Fare.Rise (Chart.vertK d) (B.bid z i X) ((p t).fare X) := by
    rw [Price.fare_scale _ l.pos, ← l.bench.fare_eq hv]
    refine Fare.Rise.smul ?_ l.pos.le
    simpa only [v, w, base, map_smul] using l.bench.fare_rise hw ((B.M i).unit_pos.nn.smul ht.le) X
  have fits (t : ℝ) (ht : 0 < t) (hv : v t ∈ (B.M i).tube) :
      (data B d i z).Fits (p t) := by
    refine ⟨?_, fun X => (rise t ht hv X).le, fun X => ?_, fun r X => ?_⟩
    · have h := (l.bench.disp (B.M i).base_mem hv).scale 1 k 0
      rw [Price.scale_one] at h
      apply h.mono
      change (4 : ℝ) * d ≤ Chart.vertK d
      unfold Chart.vertK
      linarith
    · exact (le_add_of_nonneg_right (abs_nonneg _)).trans ((rise t ht hv X).stamp 0)
    · exact (le_add_of_nonneg_left (norm_nonneg _)).trans ((rise t ht hv X).stamp r)
  intro S hS ε hε
  have a : Tendsto v (𝓝[>] 0) (𝓝[(B.M i).tube] w) :=
    tendsto_lift hw (B.M i).base_mem
  have b (X) : Tendsto (fun t => (p t).mass X) (𝓝[>] 0) (𝓝 ((data B d i z).mass X)) := by
    simp_rw [p, k, Price.scale_mass _ l.pos]
    exact ((l.bench.tendsto_fare hw X).comp a).fare_m.const_mul _
  have c : ∀ᶠ t in 𝓝[>] 0, ∀ X ∈ S, (p t).mass X ≤ (data B d i z).mass X + ε :=
    (eventually_all_finite hS).mpr fun X _ => (b X).eventually
      (ge_mem_nhds (lt_add_of_pos_right _ hε))
  obtain ⟨t, ⟨tc, tv⟩, ht⟩ := ((c.and (tendsto_nhdsWithin_iff.mp a).2).and
    eventually_mem_nhdsWithin).exists
  exact ⟨p t, trivial, fits _ ht tv, tc⟩

private theorem Stock.series (h : B.Stock d) (hz : z ∈ L.ctube) :
    ∃ s, B.OffersSeries z s := by
  classical
  let ps (i) : DelayedPrice (B.C i).triCat :=
    if l : B.Lot d i then
      ⟨data B d i z, vert_nonneg d, l.approx hz⟩
    else
      (B.basePrice i).delay
  have pk : ∀ᶠ i in U.f, (ps i).K ≤ Chart.vertK d := by
    filter_upwards [h.lot] with i l
    dsimp only [ps]; rw [dite_eq_left l]
    exact le_rfl
  refine ⟨⟨ps, _, pk⟩, ?_, 0, ?_⟩
  · filter_upwards [h.lot] with i l X
    change _ = lateFare (ps i) X
    dsimp only [ps]; rw [dite_eq_left l]
    rfl
  · filter_upwards [h.lot] with i l
    change (B.basePrice i).Disp (ps i).base 0
    dsimp only [ps]; rw [dite_eq_left l]
    exact Price.Disp.refl _

end

variable [Price.InitialAPI] [BUP.Law]

private theorem at_pos (h : B.InPrint d P) (hz : z ∈ L.tube) :
    (B.K P).Valid ∧ (B.bookPrice P z).Complete ∧ ∀ X : (B.K P).pre.Obj,
      (B.bookPrice P z).fare ((B.K P).ob X) = B.bidLimit P z X := by
  have := h.stock.ci
  have hz' := L.tube_subset_ctube hz
  obtain ⟨s, a⟩ := h.stock.series hz'
  have m := a.matched hz h
  let Q := (B.K P).price s
  have eq (X : (B.K P).pre.Obj) : Q.fare ((B.K P).ob X) = B.bidLimit P z X := by
    have t := (h.tendsto_bid hz' X).congr' (a.fare.mono fun i g => g (X.1 i))
    exact Fare.ext ((m.mass X).trans t.fare_m.limUnder_eq)
      ((m.charge X).trans t.fare_Z.limUnder_eq)
      (fun p => (m.r p X).trans (t.fare_r p).limUnder_eq)
  have ex : ∃ Q : Price (B.K P).cat.triCat, ∀ X : (B.K P).pre.Obj,
      Tendsto (fun i => B.bid z i (X.1 i)) U.f (𝓝 (Q.fare ((B.K P).ob X))) :=
    ⟨Q, fun X => by rw [eq]; exact h.tendsto_bid hz' X⟩
  have eqPrice : B.bookPrice P z = Q := by
    apply Price.fare_ext
    intro X
    obtain ⟨x, ⟨i⟩⟩ := m.valid.exists_rep X
    rw [← Price.fare_iso _ i, ← Q.fare_iso i, eq]
    exact tendsto_nhds_unique (Classical.epsilon_spec ex x) (h.tendsto_bid hz' x)
  rw [eqPrice]
  exact ⟨m.valid, m.complete, eq⟩

public theorem InPrint.issued (h : B.InPrint d P) : B.Issued d P :=
  ⟨h, (at_pos h L.base_mem).1, fun hz => (at_pos h hz).2.1, fun hz => (at_pos h hz).2.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog
