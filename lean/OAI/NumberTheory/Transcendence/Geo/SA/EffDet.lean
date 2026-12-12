module

public import OAI.NumberTheory.Transcendence.Eff.MatrixSADefs
public import OAI.NumberTheory.Transcendence.Geo.SA.EffArithmetic
public import OAI.NumberTheory.Transcendence.Eff.Matrix
public import OAI.NumberTheory.Transcendence.Eff.Arithmetic
public import OAI.NumberTheory.Transcendence.Eff.Finsets

/-!
# Determinant, effective semialgebraic
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

@[effect] theorem eff_perm_sign_int :
    Can (ALL (ι : Type) [ERep ι] [Fintype ι] [DecidableEq ι],
      finData ι ⟶ₑ getE (fun σ : Equiv.Perm ι => (σ.sign : ℤ))) := by
  eff_intro' ι σ
  eff_via ((1 : Matrix ι ι ℤ).submatrix σ id).det
  · eff
  · rw [Matrix.det_permute]; simp

namespace esa

variable [ESABase]

@[effect] theorem det :
    Can (ECODE X R, ALL [CommRing R] (ι : Type) [ERep ι] [Fintype ι] [DecidableEq ι],
      saRing R ⟶ₑ finData ι ⟶ₑ
      SAINPUT M : X → Matrix ι ι R, esa (fun x => (M x).det)) := by
  simp only [Matrix.det_apply']
  esa_eff


omit [ESABase] in
@[effect] theorem matrix_of :
    Can (ECODE X R,
      ALL (m n : Type) [ERep m] [ERep n],
      SAINPUT M : X → m → n → R, esa (fun x => Matrix.of (M x))) := by
  eff_intro' X R m n M
  eff_change esa M
  eff

end esa
end OAI.NumberTheory.Transcendence.Effective
