module

public import OAI.NumberTheory.Langlands.SU2.Matrix
public import OAI.NumberTheory.Langlands.FRep.Symmetric
public import OAI.NumberTheory.Langlands.SymmetricPower.Binary

/-!
# Symmetric-power representations of SU(2)
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.SU2
open Module Matrix

/-- The standard two-dimensional representation. -/
@[instance_reducible] def std : FRep ℂ SU2 :=
  FRep.of (Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp mat.toMonoidHom)

theorem std_ρ (u : SU2) : std.ρ u = Matrix.toLin' (mat u) := rfl

def stdBasis : Basis (Fin 2) ℂ std := Pi.basisFun ℂ (Fin 2)

theorem std_torus (z : Circle) (i : Fin 2) :
    std.ρ (torus z) (stdBasis i) = ![(z : ℂ), ↑(z⁻¹ : Circle)] i • stdBasis i := by
  rw [std_ρ, mat_torus]
  change Matrix.toLin' _ (Pi.basisFun ℂ _ i) =
    _ • Pi.basisFun ℂ (Fin 2) i
  funext j
  by_cases h : j = i <;> simp [h]

@[simp] theorem isContinuous_std : std.IsContinuous := by
  intro x f
  change Fin 2 → ℂ at x
  change (Fin 2 → ℂ) →ₗ[ℂ] ℂ at f
  exact f.continuous_of_finiteDimensional.comp (mat.continuous.matrix_mulVec continuous_const)

@[simp] theorem dim_std : std.dim = 2 := by
  rw [FRep.dim, finrank_eq_card_basis stdBasis, Fintype.card_fin]

theorem char_std (u : SU2) : std.char u = 2 * u.re := by
  unfold FRep.char
  rw [std_ρ]
  exact (Matrix.trace_toLin'_eq _).trans (trace_mat u)

theorem std_faithful : Function.Injective std.ρ := Matrix.toLin'.injective.comp mat_injective

/-- n'th symmetric power of the standard representation. -/
def sym (n : ℕ) : FRep ℂ SU2 := std.sym n

variable (n : ℕ)

@[simp] theorem isContinuous_sym : (sym n).IsContinuous := isContinuous_std.sym n

@[simp] theorem dim_sym : (sym n).dim = n + 1 := by
  simp [sym, Nat.multichoose_two]

def symBasis : Basis (Fin (n+1)) ℂ (sym n) :=
  SymmetricPower.binaryBasis stdBasis n

theorem sym_torus (z : Circle) (j : Fin (n+1)) :
    (sym n).ρ (torus z) (symBasis n j) =
      (z : ℂ) ^ ((n : ℤ) - 2 * j.val) • symBasis n j := by
  have h := SymmetricPower.map_binaryBasis_of_diagonal stdBasis stdBasis
    _ _ (std_torus z) j
  apply h.trans
  congr 1
  change (z : ℂ) ^ (n - j.val) * ↑(z⁻¹ : Circle) ^ j.val = _
  rw [show (n : ℤ) - 2 * j.val = ↑(n - j.val : ℕ) - j.val by omega, Circle.coe_inv,
    inv_pow, zpow_sub₀ z.coe_ne_zero, zpow_natCast, zpow_natCast, div_eq_mul_inv]

theorem char_sym_torus (z : Circle) :
    (sym n).char (torus z) =
      ∑ j : Fin (n+1), (z : ℂ) ^ ((n : ℤ) - 2 * j.val) := by
  rw [FRep.char, LinearMap.trace_eq_matrix_trace ℂ (symBasis n)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, sym_torus, map_smul, Basis.repr_self]
  simp

end OAI.NumberTheory.Langlands.SU2
