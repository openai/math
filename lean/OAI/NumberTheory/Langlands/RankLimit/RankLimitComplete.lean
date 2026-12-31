module

public import OAI.NumberTheory.Langlands.RankLimit
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.UltraLimit.UltraComplete
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Rank completeness of ultralimits

Via the metric ultralimit.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.RankLimit

open Filter

variable {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ} {M : Type*}
  [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)]
  [Lattice M] [BoundedOrder M] [Ranked M]
  (f : RankLimit U L c M)

attribute [local instance] Ranked.metricSpace

local notation "sc" => fun i => Real.toNNReal (c i)
local notation "X" => UltraLimit (X := L) U.ultra (sc) ⊥

private theorem lim (x y : ∀ i, L i) :
    Tendsto (fun i => (sc) i * dist (x i) (y i)) U.f
      (nhds (dist (f x) (f y))) := by
  rw [dist_eq_rdist]
  apply (f.tendsto_rdist x y).congr'
  filter_upwards [f.nonneg] with i hi
  exact (by rw [Real.coe_toNNReal _ hi, dist_eq_rdist])

private theorem iso_eq {x y : ∀ i, L i} {p q : X}
    (hx : UltraLimit.Represents x p) (hy : UltraLimit.Represents y q) :
    dist (f x) (f y) = dist p q :=
  tendsto_nhds_unique (f.lim x y) (hx.tendsto_dist hy)

private theorem via_ultra [CompleteSpace X] (surj : Function.Surjective f) : RankCC M := by
  let g (x : X) := f x.rep
  have hg : Isometry g := Isometry.of_dist_eq fun x y =>
    f.iso_eq x.represents_rep y.represents_rep
  have hgs : Function.Surjective g := by
    intro b
    obtain ⟨x, rfl⟩ := surj b
    let p : X := UltraLimit.mk x (.of_tendsto (f.lim x ⊥))
    have hx : UltraLimit.Represents x p := UltraLimit.represents_mk ..
    exact ⟨p, dist_eq_zero.mp ((f.iso_eq p.represents_rep hx).trans (dist_self p))⟩
  have : CompleteSpace M := completeSpace_of_isComplete_univ
    (by rw [← hgs.range_eq, ← Set.image_univ,
        isComplete_image_iff hg.isUniformInducing]; exact isClosed_univ.isComplete)
  exact RankMetric.rankCC_of_completeSpace _


public theorem rankCC [∀ i, RankCC (L i)] (surj : Function.Surjective f) :
    RankCC M :=
  letI (i : I) := RankMetric.completeSpace (L i)
  f.via_ultra surj

public theorem rankCC_of_ci [U.CI] (surj : Function.Surjective f) :
    RankCC M :=
  letI : CompleteSpace X := UltraLimit.completeSpace_of_ci (UFrame.CI.exists_tendsto U)
  f.via_ultra surj

end OAI.NumberTheory.Langlands.RankLimit
