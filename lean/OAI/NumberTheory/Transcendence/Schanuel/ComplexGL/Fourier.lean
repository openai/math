module

public import OAI.NumberTheory.Transcendence.Schanuel.ComplexGL.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# ComplexGL Fourier step

The unitary conjugating the test diagonal to a translation.
This is the matrix computation `MatrixApprox.dft_change_idle`
with rows reindexed for each block and normalized by |Q|^(-1/2);
we directly use Mathlib character orthogonality in this form.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ComplexGL

open Matrix
open scoped ComplexConjugate

variable {Q B : Type} [Fintype Q] [DecidableEq Q] [AddCommGroup Q]
    [Fintype B] [DecidableEq B]

/-- Along the spectator index `B` the character labelling can vary. -/
theorem char_conj (χ : Q × B → Q → ℂ) (zero : ∀ i, χ i 0 = 1)
    (mul : ∀ i x y, χ i (x + y) = χ i x * χ i y)
    (sep : ∀ b i j, (∀ x, χ (i,b) x = χ (j,b) x) → i = j) :
    ∃ U : ComplexGL (Q × B), Uni U ∧ ∀ g : Q, ∀ z : ComplexGL (Q × B),
      z.val = Matrix.diagonal (fun i => χ i g) →
      z = U * (perm (Equiv.addRight g)).kronecker (1 : ComplexGL B) * U⁻¹ := by
  let μ i : AddChar Q ℂ := ⟨χ i, zero i, mul i⟩
  have sep' (b : B) (i j : Q) : μ (i,b) = μ (j,b) ↔ i = j :=
    ⟨fun h => sep b i j fun x => DFunLike.congr_fun h x,
     by rintro rfl; rfl⟩
  let s : ℂ := Real.sqrt (Fintype.card Q)
  have ss : s * s = Fintype.card Q := by
    simp [s, ← Complex.ofReal_mul]
  let U : Matrix (Q × B) (Q × B) ℂ := of fun i j =>
    if i.2 = j.2 then μ i j.1 / s else 0
  have hs : conj s = s := Complex.conj_ofReal _
  have hU : U * Uᴴ = 1 := by
    ext ⟨i,b⟩ ⟨j,c⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [U, ite_mul]
    by_cases h : c = b
    · subst c
      classical
      simp only [↓reduceIte, map_div₀, hs, div_mul_div_comm, ss, ← Finset.sum_div,
        ← AddChar.map_neg_eq_conj, ← AddChar.sub_apply]
      rw [AddChar.sum_eq_ite]
      simp [sub_eq_zero, sep', one_apply, ite_div, Fintype.card_ne_zero]
    · simp [h, one_apply, Ne.symm h]
  let V : ComplexGL (Q × B) := ⟨U, Uᴴ, hU, mul_eq_one_comm.mp hU⟩
  refine ⟨V, uni_iff.mpr rfl, fun g z hz => ?_⟩
  let P : Equiv.Perm (Q × B) := Equiv.prodCongr (Equiv.addRight g) (Equiv.refl B)
  have hperm : (perm (Equiv.addRight g)).kronecker (1 : ComplexGL B) = perm P := by
    ext ⟨i,b⟩ ⟨j,c⟩
    rw [kron_apply]
    by_cases h : i = j + g <;> simp [P, one_apply, h]
  rw [hperm, eq_mul_inv_iff_mul_eq]
  ext i j
  rw [mul_perm_apply, Units.val_mul, hz, diagonal_mul]
  change χ i g * U i j = U i (P j)
  simp [U, μ, P, mul, mul_ite, mul_comm _ (χ i g), mul_div_assoc]

end OAI.NumberTheory.Transcendence.Schanuel.ComplexGL
