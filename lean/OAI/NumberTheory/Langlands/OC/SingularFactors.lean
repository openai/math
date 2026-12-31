module

public import Mathlib.Analysis.Matrix.Spectrum
public import OAI.NumberTheory.Langlands.OC.ThinFactor

/-!
Singular value factorization implying `StdDiag`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


open Matrix

variable {m n L : Type} [Fintype m] [RCLike L]

private theorem squares (B : Matrix m n L) (j : n) (x : ℝ)
    (e : (Bᴴ * B) j j = RCLike.ofReal x) :
    ∑ i, ‖B i j‖ ^ 2 = x := by
  apply RCLike.ofReal_injective (K := L)
  rw [← e, mul_apply]
  simp only [conjTranspose_apply, RCLike.star_def, RCLike.conj_mul,
    RCLike.ofReal_sum, RCLike.ofReal_pow]

private theorem col_bound (B : Matrix m n L) (i : m) (j : n) {x : ℝ}
    (e : (Bᴴ * B) j j = RCLike.ofReal x) : ‖B i j‖ ≤ Real.sqrt x := by
  apply Real.le_sqrt_of_sq_le
  rw [← squares B j x e]
  exact Finset.single_le_sum (f := fun i ↦ ‖B i j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ _)

variable [Fintype n] [DecidableEq n]

private theorem normalize (B : Matrix m n L) (x : n → ℝ)
    (h : Bᴴ * B = diagonal (RCLike.ofReal ∘ x))
    (d : n → L) (hd : ∀ j, d j = RCLike.ofReal (Real.sqrt (x j))) :
    ∃ S : Matrix m n L, (∀ i j, ‖S i j‖ ≤ 1) ∧ S * diagonal d = B ∧ Sᴴ * B = diagonal d := by
  have e j : (Bᴴ * B) j j = RCLike.ofReal (x j) := by rw [h]; simp
  have bd i j : ‖B i j‖ ≤ ‖d j‖ := by
    simpa [hd, abs_of_nonneg (Real.sqrt_nonneg _)] using col_bound B i j (e j)
  let D := diagonal fun j ↦ (d j)⁻¹
  refine ⟨B * D, ?_, ?_, ?_⟩
  · intro i j
    unfold D
    rw [mul_diagonal, ← div_eq_mul_inv, norm_div]
    exact div_le_one_of_le₀ (bd i j) (norm_nonneg _)
  · ext i j
    unfold D
    rw [mul_diagonal, mul_diagonal, ← div_eq_mul_inv]
    by_cases z : d j = 0
    · have w := bd i j
      simp [z] at w
      simp [w]
    · exact div_mul_cancel₀ _ z
  · have q : Dᴴ = D := by simp [D, hd, RCLike.star_def]
    rw [conjTranspose_mul, Matrix.mul_assoc, h, q]
    unfold D
    rw [diagonal_mul_diagonal]
    congr 1
    funext j
    have hx : 0 ≤ x j := by rw [← squares B j _ (e j)]; positivity
    have g : RCLike.ofReal (x j) = d j * d j := by
      rw [hd, ← RCLike.ofReal_mul, Real.mul_self_sqrt hx]
    rw [Function.comp_apply, g]
    by_cases z : d j = 0
    · simp [z]
    · exact inv_mul_cancel_left₀ z _

/-- Singular numbers, with multiplicities and possibly extra zeros. -/
def sigmaNum (A : Matrix m n L) (j : n) : ℝ :=
  Real.sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues j)

theorem sigmaNum_factor (A : Matrix m n L) :
    ThinFactor A (diagonal (RCLike.ofReal ∘ sigmaNum A)) ∧
    ThinFactor (diagonal (RCLike.ofReal ∘ sigmaNum A)) A := by
  have h := isHermitian_conjTranspose_mul_self A
  let U : Matrix n n L := h.eigenvectorUnitary.val
  have e : U * Uᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have p : Uᴴ * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have u i j : ‖U i j‖ ≤ 1 := by simpa using col_bound U i j (x := 1) (by simp [p])
  have g : (A * U)ᴴ * (A * U) = diagonal (RCLike.ofReal ∘ h.eigenvalues) := by
    have s := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at s
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ]
    exact s
  obtain ⟨S,b,minc,maxc⟩ := normalize _ _ g (RCLike.ofReal ∘ sigmaNum A) (fun _ ↦ rfl)
  constructor
  · refine ⟨S, Uᴴ, b, fun i j ↦ by simpa using u j i, ?_⟩
    rw [minc, Matrix.mul_assoc, e, Matrix.mul_one]
  · refine ⟨Sᴴ, U, fun i j ↦ by simpa using b j i, u, ?_⟩
    rw [Matrix.mul_assoc, maxc]

variable {K : Type} [NormedField K] {s : Scale} {X Y : Space s}
variable [∀ i, DecidableEq (X.basis i)]

def sigmaRods (e : K ≃+* L) (m : Mat X Y K) : Rods X K :=
  fun i j ↦ e.symm (RCLike.ofReal (sigmaNum ((m i).map e) j))

variable (e : K ≃+* L) (he : ∀ x, ‖e x‖ = ‖x‖) (m : Mat X Y K)
include he

theorem norm_sigmaRods (i j) : ‖sigmaRods e m i j‖ = sigmaNum ((m i).map e) j := by
  rw [← he]
  simp [sigmaRods, sigmaNum, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem stdDiag_sigma : StdDiag m (sigmaRods e m) := by
  have ge x : ‖e.symm x‖ = ‖x‖ := by rw [← he]; simp
  refine .ofThin rfl fun i ↦ ?_
  obtain ⟨f,g⟩ := sigmaNum_factor ((m i).map e)
  have t : ((m i).map e).map e.symm = m i := by ext; simp
  have v : (diagonal (RCLike.ofReal ∘ sigmaNum ((m i).map e))).map e.symm =
      Rods.diag (sigmaRods e m) i := by
    rw [Rods.diag_coord]
    ext; simp [diagonal_apply, sigmaRods, apply_ite e.symm]
  exact t ▸ v ▸ And.intro (f.map e.symm ge) (g.map e.symm ge)

end OAI.NumberTheory.Langlands.OC
