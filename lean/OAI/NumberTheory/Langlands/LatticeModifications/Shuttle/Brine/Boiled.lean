module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine.Wear
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.LoopRide
public import OAI.NumberTheory.Langlands.Probe.Travel
public import OAI.NumberTheory.Langlands.Probe.Funding
import OAI.NumberTheory.Langlands.Probe.Reach
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Posted rides commute with cuts
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine

open _root_.CategoryTheory DG Filter Topology Probe Stem

variable {ι : Type} [Fintype ι] {d : ι → ℕ}
variable {I : Type} {U : UFrame I} [RoofLaw] [BUP.Law] [U.CI]
variable [PricingAPI] {b c : Bay U}

abbrev seaPrice (b : Bay U) : {p : Price b.sea.triCat // p.Complete} :=
  ⟨b.price, b.matchNow.complete⟩

abbrev boiling (b : Bay U) (d : ι → ℕ) :=
  Probe.price d (seaPrice b)

variable {S : Shape}

abbrev trolley (r : b.Ride c S) (i : S.Obj) (d : ι → ℕ) :=
  (r.stop i).post (Probe.shape ℚ d)

variable {z : ι → ℂ}

lemma trolleyRack [ComparisonAPI] [b.Coins] [c.Coins]
    (r : b.Ride c S) (i : S.Obj) (hz : z ∈ upper) :
    Rack (boiling b d z) (boiling c d z) (trolley r i d).h := by
  refine ⟨(trolley r i d).exact, ?_⟩
  refine Reached.strict (reach_post
    (model d (seaPrice b)).toView (model d (seaPrice c)) (r.stop i) ?_ ?_ ?_ hz)
  · intro p X h q lt
    rw [sub_zero] at lt
    exact (r.pays i).high_sea (r.points i) (h lt)
  · intro p X h
    rw [add_zero]
    exact (r.pays i).low_sea (r.points i) h
  · obtain ⟨k,_,h⟩ := (r.pays i).cost (r.points i)
    exact ⟨k,h⟩

@[expose] def Fare (r : b.Ride c S) (i : S.Obj) (K : ℝ) : Prop :=
  ∀ V, c.price.mass ((r.low.ob V).ob i) ≤ K * b.price.mass V

lemma fare_bound [FundingAPI]
    {r : b.Ride c S} {i : S.Obj} {K : ℝ} (hz : z ∈ upper)
    (h : Fare r i K) (V) :
    (boiling c d z).mass ((trolley r i d).ob V) ≤
      (gauge d).lift (gauge d) z z * max 0 K * (boiling b d z).mass V :=
  (funded d (seaPrice b) hz).lift hz (funded d (seaPrice c) hz) (le_max_left ..)
    (fun x _ => (h (V.ob (corner d x))).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (b.price.mass_nonneg _)))

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine
