module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
import OAI.NumberTheory.Langlands.Tail
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# A taper for error terms

Weighted sums of phase tails, continuous through uniformly banded limits.
Specialized to the apron sizes in the single-defect estimate.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open _root_.Filter Topology


namespace Fare

open Langlands

/-- Width 0.075 taper, for use on width 0.08 apron. -/
@[expose] def taper (w : Fare) (φ : ℝ) :=
  200 * ((∑' k : ℕ, w.r (φ-0.075-1-k/2)) + ∑' k : ℕ, w.r (φ+0.075+k/2))

@[simp] theorem taper_smul (w : Fare) (a φ : ℝ) :
    (a • w).taper φ = a * w.taper φ := by
  unfold taper; simp only [smul_r, tsum_mul_left]; ring

theorem Basic.taper_nonneg {w : Fare} (h : w.Basic) (φ) : 0 ≤ w.taper φ :=
  mul_nonneg (by norm_num) (add_nonneg (tsum_nonneg fun _ => h.noneg _) (tsum_nonneg fun _ => h.noneg _))

@[expose] def Belt (w : Fare) (a b : ℝ) := ∀ p, p+1 < a ∨ b < p → w.r p = 0

theorem tendsto_taper {a b : ℝ} {I : Type*} {l : Filter I} [l.NeBot] {f : I → Fare} {w}
    (t : Tendsto f l (𝓝 w)) (z : ∀ᶠ i in l, (f i).Belt a b) (φ : ℝ) :
    Tendsto (fun i => (f i).taper φ) l (𝓝 (w.taper φ)) := by
  have h (p : ℕ → ℝ) (hp : ∀ᶠ k in atTop, p k+1 < a ∨ b < p k) :
      Tendsto (fun i => ∑' k, (f i).r (p k)) l (𝓝 (∑' k, w.r (p k))) := by
    obtain ⟨n,hn⟩ := eventually_atTop.mp hp
    have tr (v) (hv : Belt v a b) :
        ∑' k, v.r (p k) = ∑ k ∈ Finset.range n, v.r (p k) :=
      tsum_eq_sum fun k hk => hv _ (hn k (by simpa using hk))
    rw [tr w (fun p hp => tendsto_nhds_unique_of_eventuallyEq (t.fare_r p)
      tendsto_const_nhds (z.mono fun _ hi => hi p hp))]
    exact (tendsto_finsetSum (Finset.range n) (fun k _ => t.fare_r (p k))).congr'
      (z.mono fun _ hi => (tr _ hi).symm)
  unfold taper
  refine Tendsto.const_mul _ ((h _ ?_).add (h _ ?_))
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*(φ-a)))] with k hk
    left; linarith
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*(b-φ)))] with k hk
    right; linarith

end Fare
end OAI.NumberTheory.Langlands.LatticeModifications.Lab

namespace OAI.NumberTheory.Langlands.Price
open LatticeModifications.Lab
variable {C : TriCat} (P : Price C)

theorem taper_nonneg (X : C) (φ) : 0 ≤ (P.fare X).taper φ := (P.fare_basic X).taper_nonneg _

private theorem taper_eq (X : C) (φ) :
    (P.fare X).taper φ = tailConst 0.005 *
      (P.tailLo (φ-0.075) X + P.tailUp (φ+0.075) X) := by
  rw [show tailConst 0.005 = 200 by unfold tailConst; norm_num]
  rfl

theorem taper_zero {X : C} {φ} (h : P.Icc (φ-0.075) (φ+0.075) X) :
    (P.fare X).taper φ = 0 := by
  rw [taper_eq,P.tailLo_ge h.1,P.tailUp_low h.2,add_zero,mul_zero]

theorem lower_le_taper (X : C) (φ) :
    P.mass (P.lower (φ-0.08) X) ≤ (P.fare X).taper φ := by
  rw [taper_eq,P.tailLo_split _ (P.cut (φ-0.08) X)]
  refine tailConst_bound (by norm_num)
    (add_nonneg (add_nonneg (P.tailLo_nonneg ..) (P.tailLo_nonneg ..)) (P.tailUp_nonneg ..)) ?_
  intro d hd dd hd'
  refine (P.tailLo_large (p := φ-0.075) hd hd'
    (P.low_mono (P.lower_low _ _) (by linarith))).trans ?_
  have h (Z) := P.tailLo_nonneg (φ-0.075) Z
  linarith [h (P.upper (φ-0.08) X),h (P.lower (φ-0.08) X),P.tailUp_nonneg (φ+0.075) X]

theorem upper_le_taper (X : C) (φ) :
    P.mass (P.upper (φ+0.08) X) ≤ (P.fare X).taper φ := by
  rw [taper_eq,P.tailUp_split _ (P.cut (φ+0.08) X)]
  refine tailConst_bound (by norm_num)
    (add_nonneg (P.tailLo_nonneg ..) (add_nonneg (P.tailUp_nonneg ..) (P.tailUp_nonneg ..))) ?_
  intro d hd dd hd'
  refine (P.tailUp_large (p := φ+0.075) hd hd'
    (P.high_ge (P.high_mono (P.upper_high _ _) (by linarith)))).trans ?_
  have h (Z) := P.tailUp_nonneg (φ+0.075) Z
  linarith [h (P.upper (φ+0.08) X),h (P.lower (φ+0.08) X),P.tailLo_nonneg (φ-0.075) X]

end OAI.NumberTheory.Langlands.Price

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open _root_.Filter Topology

variable {ι : Type} {L : Lab ι} {C : TriCat} {P : L.Chart C} {d : ℕ}
  [Price.InitialAPI]

theorem Chart.Bench.belt (h : P.Bench d) {z w a b} (hz : z ∈ L.tube)
    (hw : w ∈ L.ctube) {X} (x : (P.price z).Ioc a b X) :
    (P.fare w X).Belt (a-4*d) (b+4*d) :=
  fun q o => o.elim (h.fare_ge hz hw ((P.price z).high_ge x.1) q)
    (h.fare_low hz hw x.2 q)

theorem Chart.Bench.tendsto_taper (h : P.Bench d) {w} (hw : w ∈ L.ctube) (X) (φ) :
    Tendsto (fun z => ((P.price z).fare X).taper φ) (𝓝[L.tube] w)
      (𝓝 ((P.fare w X).taper φ)) := by
  have := neBot_tube hw
  obtain ⟨a,b,x⟩ := (P.price L.base).bounded X
  refine Fare.tendsto_taper (a:=a-4*d) (b:=b+4*d) (h.tendsto_fare hw X) ?_ φ
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  rw [← h.fare_eq hz]
  exact h.belt L.base_mem (L.tube_subset_ctube hz) x

theorem Catalog.InPrint.taper [BookLaw]
    {I : Type} {U : UFrame I} {B : Catalog U L} {p : Press B.C}
    (h : B.InPrint d p) {w} (hw : w ∈ L.ctube) (X : (B.K p).pre.Obj) (φ) :
    Tendsto (fun i => (B.bid w i (X.1 i)).taper φ) U.f
      (𝓝 (((B.print p).P.fare w ((B.K p).ob X)).taper φ)) := by
  obtain ⟨a,b,x⟩ := h.band X.2
  refine Fare.tendsto_taper (a:=a-4*d) (b:=b+4*d) (h.fare hw X) ?_ φ
  filter_upwards [h.stock.lot,x] with i k xi q o
  rw [bid,Fare.smul_r,k.bench.belt (B.M i).base_mem (k.safe.maps_closed hw) xi q o,mul_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Lab
