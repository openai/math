module

public import OAI.NumberTheory.ShaAV.PV.Forms
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinants of forms
-/

namespace SAV.PV

/-- If each row has a fixed degree, the determinant is a form of the total degree. -/
public theorem forms_det_mem (X : PV) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} (M : X → Matrix ι ι ℂ)
    (h : ∀ i j, (fun x => M x i j) ∈ X.forms (d i)) :
    (fun x => (M x).det) ∈ X.forms (∑ i, d i) := by
  let N (i j : ι) (x : X) := M x j i
  have he : (fun x => (M x).det) = (Matrix.of N).det := by
    funext x
    rw [← Matrix.det_transpose (M x)]
    exact ((Pi.evalRingHom _ x).map_det (Matrix.of N)).symm
  rw [he, Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  apply Submodule.smul_of_tower_mem _ (σ.sign : ℤ)
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using X.one_mem
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact X.mul_mem (h a (σ a)) ih

end SAV.PV
