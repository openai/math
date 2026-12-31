module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Generate
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Slide
public import OAI.NumberTheory.Langlands.BenchNear
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps

/-!
# The support calculus with high polarization
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse

open Lab
open scoped NNRat

theorem Slide.plenty [Price.InitialAPI] {C : TriCat} {ι E : Type}
    [AddCommMonoid E] [Module ℚ≥0 E]
    {A : Action C E} {v} {L : Lab ι} {P : L.Chart C} {D}
    (h : Slide A P v) (b : P.Bench D) :
    A.liftId.Plenty := by
  intro r δ hδ
  obtain ⟨y, hy⟩ := L.exists_pos
  obtain ⟨k,hk,w⟩ := compact_fits (L := L) ((r.map v).finite_toSet.isCompact)
    (isCompact_singleton (x := y)) (by simpa)
  let s := δ / (4 * D + 1)
  have hs : 0 < s := by unfold s; positivity
  let z := ic (s⁻¹ • k • y)
  have hz : z ∈ L.tube := by
    rw [mem_tube, im_ic]
    exact (hy.smul hk).smul (by positivity)
  refine ⟨⟨P.price z, P.price z, Price.Display.refl _⟩, fun d hd p X a => ?_⟩
  have f : L.Fits (v d) (s • im z) := by
    rw [im_ic, smul_inv_smul₀ hs.ne']
    exact w _ (List.mem_map_of_mem hd) _ rfl
  have t := (b.ride_real hz hs f.neg).2.disp
  rw [map_neg, ← sub_eq_add_neg] at t
  refine (P.price z).low_mono ((h.display hz d).low (t.low a)) ?_
  have e : s * (4 * (D : ℝ) + 1) = δ :=
    div_mul_cancel₀ _ (by positivity)
  linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
