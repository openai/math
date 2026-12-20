module

public import OAI.NumberTheory.ShaAV.Smooth.DPol
public import OAI.NumberTheory.ShaAV.PV.Forms

/-!
# Tangent vectors and chart normalization
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.PV
variable (X : PV)

lemma aff_eq_smul_coord (x : X) (i : X.ι) :
    X.aff x i = (X.coord x i)⁻¹ • X.coord x := by
  funext j
  simp [aff, div_eq_inv_mul]

lemma eval_aff_eq_zero {d : ℕ} {f : MvPolynomial X.ι ℂ}
    (hf : f.IsHomogeneous d) (hv : ∀ y, f.eval (X.coord y) = 0) (x : X) (i : X.ι) :
    f.eval (X.aff x i) = 0 := by
  rw [X.aff_eq_smul_coord, hf.eval_smul, hv, mul_zero]

lemma mem_tangent_aff {x : X} {i : X.ι} (hx : X.coord x i ≠ 0) {v : X.ι → ℂ} :
    v ∈ X.tangent x i ↔
      v i = 0 ∧ ∀ (d : ℕ) (f : MvPolynomial X.ι ℂ),
        f.IsHomogeneous d → (∀ y, f.eval (X.coord y) = 0) → dPol f (X.aff x i) v = 0 := by
  rw [X.mem_tangent, X.aff_eq_smul_coord]
  refine and_congr Iff.rfl (forall_congr' fun d => forall_congr' fun f =>
    forall_congr' fun hf => forall_congr' fun _ => ?_)
  rw [dPol_smul_point _ _ hf,
    mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hx))]

end SAV.PV
