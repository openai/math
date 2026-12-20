module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Measure preserving reshuffles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HR

open MeasureTheory Set

variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]

lemma vol_uncurry (s : Set (I × J → ℝ)) :
    volume ((fun (x : I → J → ℝ) ij ↦ x ij.1 ij.2) ⁻¹' s) = volume s := by
  let f := (MeasurableEquiv.curry I J ℝ).symm
  have h : MeasurePreserving f := by
    refine ⟨f.measurable, Eq.symm (Measure.pi_eq ?_)⟩
    intro u hu
    have heq : f ⁻¹' univ.pi u = univ.pi (fun i ↦ univ.pi fun j ↦ u (i,j)) := by
      ext
      simp only [mem_preimage, mem_univ_pi, Prod.forall]
      rfl
    rw [Measure.map_apply f.measurable (MeasurableSet.univ_pi hu), heq, Fintype.prod_prod_type]
    simp only [volume_pi, Measure.pi_pi]
  exact h.measure_preimage_emb f.measurableEmbedding s

lemma vol_curry (e : I × J ≃ L) (s : Set (I → J → ℝ)) :
    volume ((fun (x : L → ℝ) i j ↦ x (e (i,j))) ⁻¹' s) = volume s := by
  have he := volume_preserving_arrowCongr' e.symm (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id _)
  let t : Set (I × J → ℝ) := (fun x i j ↦ x (i,j)) ⁻¹' s
  exact (he.measure_preimage_emb (MeasurableEquiv.measurableEmbedding _) t).trans
    (vol_uncurry t).symm

lemma vol_flip (s : Set (I → J → ℝ)) :
    volume ((fun (x : J → I → ℝ) i j ↦ x j i) ⁻¹' s) = volume s := by
  refine Eq.trans ?_ (vol_curry (Equiv.prodComm I J) s)
  exact vol_uncurry ((fun (x : J × I → ℝ) i j ↦ x (j,i)) ⁻¹' s)

end OAI.NumberTheory.RankCircuits.HR
