module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Landfall
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Shoal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trade
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Taxes
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Area

/-!
# Calibrated sampler duties
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} (X : D.PeakBody f) {A B : R.Alg}

namespace Lake

open Sampling
open scoped OnPeak

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
variable [ChartDimAPI R.k] [ECyAPI R.k]

variable [Cup.API R.k] [AreaAPI R] [Good (pt R.k)]
variable [CycleAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k] [CarrierAPI R.k]
variable {X} [NeZero X.O.level]

lemma duty (b : Bridge X) (w : Floe X) {C : X.farm.Crop} {θ : high X} {μ wt}
    (k : C.Minted (S.dim + S.dim) θ μ) (rate : RootRate X.r wt μ)
    (runs : ∀ z, Match w θ z → b.deck.Flow z)
    (G : X.dome.Pic) (Φ : VDivR X.farm.param) :
    ∃ s, VDivR.BoundedBy Φ (ptMap X.farm.spIncl '' s.set) ∧
      Crystal b w (shard b w s) ∧
      taxes b.deck X.r C.dim (shard b w s)
        (EPicR.pull (shard b w s).map (EPicR.pull b.projection.gdMap G))
        wt (X.dome.index C G Φ) := by
  let I : Finset C.ι := Finset.univ.filter (fun i => 0 < (C.row i).eval Φ)
  obtain ⟨s,g⟩ := k.gather I
  have p := k.patch g
  have c := shard_crystal b w s
    (k.fertile.stage.fresh k.valid.fresh).toAiry k.fertile.stage.proper p.whole
  obtain ⟨z,m⟩ := obtain_match w θ
  refine ⟨s,k.bounded (fun _ => w.top) g Φ (fun i hi => by simpa [I] using hi), c, μ, _,_,
    by rw [k.dim],rate,⟨z,runs z m,c.landing m k.fertile⟩,?_⟩
  let ls := List.replicate C.dim G
  have cost := k.cost ls (by rw [List.length_replicate,k.dim]) I s.set p.marks
  have push := k.valid.laws.push k.fertile.stage w.dimSp c.charted c.dim c.pure
    (grainMap ..) c.cart (ls:=ls) (by rw [k.fertile.port]; simp) (sliver _ θ)
  erw [c.deposit,shard_range] at push
  erw [push,List.map_replicate] at cost
  have e := (eq_div_iff (by positivity)).mp cost
  erw [Dome.index, ← Finset.sum_filter,mul_comm,← EPicR.pull_comp]
  erw [← k.dim] at e
  exact e

end Lake
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
