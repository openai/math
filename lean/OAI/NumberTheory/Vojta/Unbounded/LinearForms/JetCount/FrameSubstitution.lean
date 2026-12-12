module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.SharedFactors
import OAI.NumberTheory.ABC.Witt.Bounds

public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} [Fact p.Prime]
  {α R : Type} [Fintype α] [CommRing R]

lemma waeval_pull {A : Type*} [CommRing A] [Algebra R A]
    (x : α → W p s A) (m : Matrix α α (W p s R)) (f : WP α s R) :
    waeval x (pull m f) = waeval ((m.map (W.map (algebraMap R A))).mulVec x) f := by
  rw [pull, algHom_waeval]
  apply waeval_congr
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, map_waeval_wx]

lemma deg_pull (m : Matrix α α (W p s R)) {d : ℝ} {f : WP α s R}
    (hf : Deg (wt p) d f) : Deg (wt p) d (pull m f) := by
  refine hf.waeval_wt fun i => ?_
  rw [← zero_add (1 : ℝ)]
  exact WDeg.sum fun _ _ => WDeg.map_C.mul WDeg.wx

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
