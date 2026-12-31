module

public import OAI.NumberTheory.Langlands.CompactFourierBasic
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.Analysis.Langlands.Integral

/-!
# Single-mode polynomials and projections
-/

public section

noncomputable section

open MeasureTheory
open scoped Matrix ComplexConjugate OAI.Analysis.Langlands.Frobenius

namespace OAI.NumberTheory.Langlands.UDual

open Analysis.Langlands MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] (X : UDual G)

lemma poly_apply (A : X.Mat) (g : G) :
    X.poly A g = X.dim * (A * X.ρ g).trace := rfl

lemma poly_eq_sum (A : X.Mat) :
    X.poly A = ∑ i, ∑ j, (X.dim * A i j) • X.coeff j i := by
  ext
  simp only [poly_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, coeff, URep.coeff_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

lemma poly_mem_trig (A : X.Mat) : X.poly A ∈ trig G := by
  rw [poly_eq_sum]
  refine Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ ?_))
  exact Submodule.subset_span ⟨X.urep, j, i, rfl⟩

lemma conj_poly_apply (A : X.Mat) (g : G) :
    conj (X.poly A g) = X.poly Aᴴ g⁻¹ := by
  rw [poly_apply, poly_apply, map_mul, map_natCast]
  rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.trace_mul_comm, ρ, URep.ρ_inv]

lemma poly_one_apply (g : G) :
    X.poly 1 g = X.dim * X.char g := by rw [poly_apply, one_mul]; rfl

@[simp]
lemma poly_zero : X.poly 0 = 0 := by
  ext; simp [poly_apply]

lemma poly_add (A B : X.Mat) : X.poly (A + B) = X.poly A + X.poly B := by
  ext; simp [poly_apply, add_mul, mul_add]

lemma poly_smul (c : ℂ) (A : X.Mat) : X.poly (c • A) = c • X.poly A := by
  ext
  simp only [poly_apply, smul_mul_assoc, Matrix.trace_smul, ContinuousMap.smul_apply,
    smul_eq_mul]
  rw [mul_left_comm]

lemma poly_mul_left (A : X.Mat) (a g : G) :
    X.poly A (a * g) = X.poly (A * X.ρ a) g := by
  rw [poly_apply, map_mul, ← mul_assoc, poly_apply]

lemma poly_mul_right (A : X.Mat) (g a : G) :
    X.poly A (g * a) = X.poly (X.ρ a * A) g := by
  rw [poly_apply, map_mul, ← mul_assoc, Matrix.trace_mul_comm, poly_apply, ← mul_assoc]

lemma poly_single (i j : Fin X.dim) (c : ℂ) :
    X.poly (Matrix.single i j c) = (X.dim * c) • X.coeff j i := by
  ext
  simp [poly_apply, Matrix.trace, Matrix.mul_apply, Matrix.single, ite_and, mul_assoc, coeff]

lemma coeff_eq_poly (i j : Fin X.dim) :
    X.coeff i j = X.poly (Matrix.single j i (X.dim : ℂ)⁻¹) := by
  have : (X.dim : ℂ) ≠ 0 := by exact_mod_cast X.dim_pos.ne'
  rw [poly_single, mul_inv_cancel₀ this, one_smul]

/-- Polynomial map bundled. -/
@[expose] def polyCLM : X.Mat →L[ℂ] C(G, ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := X.poly
      map_add' := X.poly_add
      map_smul' := X.poly_smul }

lemma polyCLM_apply (A : X.Mat) : X.polyCLM A = X.poly A := rfl

variable [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

lemma fourier_coeff (i j) :
    X.fourier (X.coeff i j) = Matrix.single j i (X.dim : ℂ)⁻¹ := by
  ext k l
  rw [X.fourier_apply (integrable_haarProb_continuous (X.coeff i j).continuous)]
  simp only [ρ, coeff, URep.coeff_apply, URep.ρ_inv, Matrix.conjTranspose_apply, Complex.star_def]
  exact (X.schur i j l k).trans (by simp [Matrix.single, and_comm])

lemma fourier_coeff_ne {Y : UDual G} (hne : X ≠ Y) (i j) :
    X.fourier (Y.coeff i j) = 0 := by
  ext k l
  rw [X.fourier_apply (integrable_haarProb_continuous (Y.coeff i j).continuous)]
  simp only [ρ, coeff, URep.coeff_apply, URep.ρ_inv, Matrix.conjTranspose_apply, Complex.star_def]
  exact Y.schur_ne X hne.symm i j l k

@[simp]
lemma fourier_poly (A : X.Mat) : X.fourier (X.poly A) = A := by
  have hd : (X.dim : ℂ) ≠ 0 := by exact_mod_cast X.dim_pos.ne'
  rw [poly_eq_sum, ← fourierCLM_apply]
  ext k l
  simp [map_sum, fourierCLM_apply, fourier_coeff, Matrix.sum_apply, Matrix.single, ite_and]
  rw [mul_right_comm, mul_inv_cancel₀ hd, one_mul]

lemma fourier_poly_ne {Y : UDual G} (hne : X ≠ Y) (A : Y.Mat) :
    X.fourier (Y.poly A) = 0 := by
  rw [poly_eq_sum, ← fourierCLM_apply]
  simp [map_sum, fourierCLM_apply, X.fourier_coeff_ne hne]

lemma poly_injective : Function.Injective X.poly :=
  Function.LeftInverse.injective (g := fun f : C(G, ℂ) => X.fourier f) (fun _ => X.fourier_poly _)

lemma poly_eq_zero {A : X.Mat} : X.poly A = 0 ↔ A = 0 := by
  rw [← X.poly_zero, X.poly_injective.eq_iff]

@[simp]
lemma fourier_proj (f : G → ℂ) : X.fourier (X.proj f) = X.fourier f :=
  X.fourier_poly _

lemma fourier_proj_ne {Y : UDual G} (hne : X ≠ Y) (f : G → ℂ) :
    X.fourier (Y.proj f) = 0 :=
  X.fourier_poly_ne hne _

lemma proj_poly (A : X.Mat) : X.proj (X.poly A) = X.poly A := by
  simp [proj]

lemma proj_eq_zero {f : G → ℂ} : X.proj f = 0 ↔ X.fourier f = 0 :=
  X.poly_eq_zero

lemma proj_apply {f : G → ℂ} (hf : Integrable f (haarProb G)) (x : G) :
    X.proj f x = X.dim * ∫ g, f g * X.char (g⁻¹ * x) ∂haarProb G := by
  have hi : Integrable (fun g => f g • X.ρ g⁻¹) (haarProb G) := X.urep.integrable_fourier hf
  rw [proj, poly_apply]
  change (X.dim : ℂ) * ((∫ g, f g • X.ρ g⁻¹ ∂haarProb G) * X.ρ x).trace = _
  rw [← integral_matrix_mul_right hi,
    ← integral_matrix_trace (integrable_matrix_mul_right hi _)]
  simp only [char, URep.char, map_mul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, ρ]

lemma proj_mem_trig (f : G → ℂ) : X.proj f ∈ trig G :=
  X.poly_mem_trig _

lemma proj_mul_left {f : G → ℂ} (hf : Integrable f (haarProb G)) (a g : G) :
    X.proj (fun x => f (a * x)) g = X.proj f (a * g) := by
  rw [proj, proj, X.fourier_mul_left hf, poly_mul_left]

lemma proj_mul_right {f : G → ℂ} (hf : Integrable f (haarProb G)) (g a : G) :
    X.proj (fun x => f (x * a)) g = X.proj f (g * a) := by
  rw [proj, proj, X.fourier_mul_right hf, poly_mul_right]

lemma integral_conj_poly_mul (A : X.Mat) {f : G → ℂ} (hf : Integrable f (haarProb G)) :
    ∫ g, conj (X.poly A g) * f g ∂haarProb G = X.dim * (Aᴴ * X.fourier f).trace := by
  have hi : Integrable (fun g => f g • X.ρ g⁻¹) (haarProb G) := X.urep.integrable_fourier hf
  rw [fourier, URep.fourier]
  change _ = (X.dim : ℂ) * (Aᴴ * (∫ g, f g • X.ρ g⁻¹ ∂haarProb G)).trace
  rw [← integral_matrix_mul_left hi,
    ← integral_matrix_trace (integrable_matrix_mul_left hi _), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [conj_poly_apply]
  simp only [poly_apply, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  ac_rfl

lemma fourier_sum_poly_of_mem {s : Finset (UDual G)} (hX : X ∈ s)
    (A : ∀ Y : UDual G, Y.Mat) :
    X.fourier (∑ Y ∈ s, Y.poly (A Y) : C(G, ℂ)) = A X := by
  rw [X.fourier_sum_continuous, Finset.sum_eq_single_of_mem X hX, X.fourier_poly]
  exact fun Y _ hne => X.fourier_poly_ne hne.symm _

lemma fourier_sum_poly_of_notMem {s : Finset (UDual G)} (hX : X ∉ s)
    (A : ∀ Y : UDual G, Y.Mat) :
    X.fourier (∑ Y ∈ s, Y.poly (A Y) : C(G, ℂ)) = 0 := by
  rw [X.fourier_sum_continuous]
  exact Finset.sum_eq_zero fun Y hY => X.fourier_poly_ne (ne_of_mem_of_not_mem hY hX).symm _

lemma fourier_sum_proj_of_mem {s : Finset (UDual G)} (hX : X ∈ s) (f : G → ℂ) :
    X.fourier (∑ Y ∈ s, Y.proj f : C(G, ℂ)) = X.fourier f :=
  X.fourier_sum_poly_of_mem hX (fun Y => Y.fourier f)

lemma fourier_sum_proj_of_notMem {s : Finset (UDual G)} (hX : X ∉ s) (f : G → ℂ) :
    X.fourier (∑ Y ∈ s, Y.proj f : C(G, ℂ)) = 0 :=
  X.fourier_sum_poly_of_notMem hX (fun Y => Y.fourier f)

end OAI.NumberTheory.Langlands.UDual
