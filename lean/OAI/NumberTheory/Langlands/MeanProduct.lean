module

public import OAI.NumberTheory.Langlands.CAT0Mean
public import OAI.Geometry.Langlands.CAT0Products
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Product barycenters
-/

public section

open WithLp

namespace OAI.NumberTheory.Langlands

open Geometry.Langlands

variable {ι X Y : Type*} [MetricSpace X] [MetricSpace Y] {s : Finset ι} {w : ι → ℝ}
  {x : ι → X} {y : ι → Y} {p : X} {q : Y}

lemma geoEnergy_prod (s : Finset ι) (w : ι → ℝ) (x : ι → X) (y : ι → Y)
    (z : WithLp 2 (X × Y)) :
    geoEnergy s w (fun i => toLp 2 (x i, y i)) z =
      geoEnergy s w x z.fst + geoEnergy s w y z.snd := by
  simp only [geoEnergy, dist_sq_prodLp, mul_add, Finset.sum_add_distrib]
  rfl

lemma IsGeoMean.prod (hp : IsGeoMean s w x p) (hq : IsGeoMean s w y q) :
    IsGeoMean s w (fun i => toLp 2 (x i, y i)) (toLp 2 (p, q)) := by
  refine ⟨hp.weights, fun z => ?_⟩
  rw [geoEnergy_prod, geoEnergy_prod, dist_sq_prodLp]
  change geoEnergy s w x p + geoEnergy s w y q +
    (∑ i ∈ s, w i) * (dist p z.fst ^ 2 + dist q z.snd ^ 2) ≤ _
  linear_combination hp.variance z.fst + hq.variance z.snd

variable [CAT0 X] [CAT0 Y] [CompleteSpace X] [CompleteSpace Y]

local instance meanProductNonempty {p} {α : Type*} [Nonempty α] : Nonempty (WithLp p α) :=
  Nonempty.map (toLp p) inferInstance

lemma geoMean_prod [Nonempty X] [Nonempty Y] (h : GeoWeights s w) (x : ι → X) (y : ι → Y) :
    geoMean s w (fun i => toLp 2 (x i, y i)) = toLp 2 (geoMean s w x, geoMean s w y) :=
  ((isGeoMean_geoMean h x).prod (isGeoMean_geoMean h y)).eq.symm

/-- Any closed convex relation between data persists at the barycenters. -/
lemma IsGeoMean.rel (hp : IsGeoMean s w x p) (hq : IsGeoMean s w y q)
    (R : X → Y → Prop) (hc : IsClosed {z : X × Y | R z.1 z.2})
    (hr : ∀ a b, R a b → ∀ c d, R c d → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      R (interp a c t) (interp b d t))
    (h : ∀ i ∈ s, 0 < w i → R (x i) (y i)) :
    R p q := by
  let S := ofLp (p := 2) ⁻¹' {z : X × Y | R z.1 z.2}
  have hs : GeoConvex S := by
    intro a ha b hb t ht ht'
    rw [interp_prodLp]
    exact hr a.fst a.snd ha b.fst b.snd hb t ht ht'
  change toLp 2 (p, q) ∈ S
  exact (hp.prod hq).mem hs (hc.preimage (prod_continuous_ofLp ..)).isComplete h

end OAI.NumberTheory.Langlands
