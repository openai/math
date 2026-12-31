module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Plate.LocalLawDefs
import OAI.NumberTheory.Langlands.FundamentalCurve.Plate.Model
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Constructions.Projective

/-!
# Uniqueness in law of scores
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Plate

open MeasureTheory Filter Topology

universe u v

variable {X : Type u} [Lattice X] [Ranked X] {S : Shifts X}
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → X} {G : Geometry S} {μ : Measure (E → ℝ)}

private theorem ae_sum (h : LinearRead μ) {I : Type*} (u : Finset I) (x : I → E) (c : I → ℝ) :
    ∀ᵐ z ∂μ, z (∑ i ∈ u, c i • x i) = ∑ i ∈ u, c i * z (x i) := by
  classical
  induction u using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using h.zero
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [h.smul (c i) (x i), h.add (c i • x i) (∑ i ∈ u, c i • x i), ih] with z a b d
    rw [b, d, a]

public theorem Scores.unique {ν} (h : Scores F G μ) (k : Scores F G ν) : μ = ν := by
  classical
  have := h.prob
  have := k.prob
  have proj : IsProjectiveLimit μ (fun u => μ.map u.restrict) := fun _ => rfl
  apply proj.unique
  intro u
  apply Measure.ext_of_charFunDual
  funext L
  let c (i : u) := L (Pi.single i 1)
  let x := ∑ i : u, c i • i.val
  have row (w : u → ℝ) : L w = ∑ i : u, c i * w i := by
    rw [← L.sum_comp_single]
    refine Finset.sum_congr rfl fun i _ => ?_
    change L (Pi.single i (w i)) = _
    rw [mul_comm]
    change _ = w i • L (Pi.single i 1)
    rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have calcLaw {m} (hm : Scores F G m) :
      (m.map u.restrict).map L = G.law (F 0) (F x) := by
    rw [Measure.map_map L.continuous.measurable u.measurable_restrict, ← hm.marginal]
    apply Measure.map_congr
    filter_upwards [ae_sum hm.toLinearRead Finset.univ (fun i : u => i.val) c] with z hz
    exact (row _).trans hz.symm
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, calcLaw h, calcLaw k]

end OAI.NumberTheory.Langlands.FundamentalCurve.Plate
