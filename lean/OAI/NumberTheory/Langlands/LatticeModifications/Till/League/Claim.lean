module

public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Scalar

import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.FareUtil
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.WardAdds
import OAI.NumberTheory.Langlands.PriceCost

/-!
# Testing scalar invertibility

On representatives, being in the scalar Ward is
equivalent to the scalar arrow having cone mass going to zero.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Till.League

open CategoryTheory _root_.Filter Topology Collapse Lab
open scoped NNRat

variable {σ : Type} {L : Lab σ} {d : Direction L} {I : Type}
    {U : UFrame I} {T : I → Till d} {dim : ℕ}
    [BookLaw] (v : League U T dim)

include v

private lemma mass {z} (hz : z ∈ d.cone.tube)
    (x : (hall U T).bup.pre.Obj) :
    Tendsto (fun i => ((T i).home.P.price z).mass (x.1 i)) U.f
      (𝓝 (((merger U T).P.price z).mass ((hall U T).bup.ob x))) := by
  have k := v.crew.stock.inPrint
  have t := k.fare (d.cone.tube_subset_ctube hz) x
  rw [k.bench.fare_eq hz] at t
  refine ((Fare.continuous_m.tendsto _).comp t).congr' ?_
  filter_upwards [v.valid] with i hi
  exact congrArg Fare.m ((Catalog.bid_family U (grounds T) z i _).trans
    (hi.bench.fare_eq hz _))

private lemma cost {z} (hz : z ∈ d.cone.tube)
    {x y : (hall U T).bup.pre.Obj} (f : x ⟶ y) :
    Tendsto (fun i => ((T i).home.P.price z).cost (((hall U T).bup.eval i).h.map f))
      U.f (𝓝 (((merger U T).P.price z).cost ((hall U T).bup.q.h.map f))) := by
  let : DG.Stable (hall U T).bup.pre := v.crew.stock.inPrint.valid.pre_stable
  obtain ⟨Z,_,t⟩ := (hall U T).bup.pre.triCat.cone f
  rw [Price.cost_eq _ ((hall U T).bup.q.exact t)]
  exact (v.mass hz Z).congr fun i => (Price.cost_eq _ (((hall U T).bup.eval i).exact t)).symm

variable [Price.InitialAPI]

set_option backward.isDefEq.respectTransparency.types false in
theorem arrow_cost {z} (hz : z ∈ d.cone.tube)
    (x : (hall U T).bup.pre.Obj) (b) :
    Tendsto (fun i => ((T i).home.P.price z).cost (((T i).mark b).arrow (x.1 i))) U.f
      (𝓝 (((merger U T).P.price z).cost ((arrow U T b).arrow ((hall U T).bup.ob x)))) := by
  obtain ⟨y,f,⟨i,h⟩,k⟩ := v.lift b x
  rw [← h, Price.cost_comp_iso]
  refine (v.cost hz f).congr' (k.mono ?_)
  rintro j ⟨l,g⟩
  exact (Price.cost_comp_iso _ _ l.hom).symm.trans (congrArg _ g)

theorem ward_iff [Module ℚ≥0 d.desk.E] {z} (hz : z ∈ d.cone.tube)
    {x : (hall U T).bup.pre.Obj} {X} (i : (hall U T).bup.ob x ≅ X)
    {p : ℚ≥0} (hp : 0 < p) :
    (arrow U T d.desk.top).Ward X ↔
    Tendsto (fun j => ((T j).home.P.price z).cost
      (((T j).mark (p • d.desk.top)).arrow (x.1 j))) U.f (𝓝 0) := by
  rw [← v.ward_scalar hp]
  have h := v.arrow_cost hz x (p • d.desk.top)
  constructor
  · intro w
    rwa [(Price.cost_eq_zero_iff ((merger U T).P.price z)).mpr (w.iso i.symm)] at h
  · exact fun g => Mark.Ward.iso ((Price.cost_eq_zero_iff _).mp (tendsto_nhds_unique h g)) i

end OAI.NumberTheory.Langlands.LatticeModifications.Till.League
