module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.TensorOracleDefs
import OAI.NumberTheory.Transcendence.Eff.Tensor
import OAI.NumberTheory.Transcendence.Eff.ZMod

/-!
# Orbit algorithms and tensor expressions

The tensor orbit problem transfers through rational extractions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open Groups Matrix Effective
open scoped Kronecker

section

variable {Γ n m n' m' : Type} [Group Γ] [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [DecidableEq n'] [Fintype n'] [DecidableEq m'] [Fintype m']
  {ρ : Γ →* GL n ZHat} {τ : Γ →* GL m ZHat} {A : Matrix n m ℚ} {B : Matrix m n ℚ}
  {ρ' : Γ →* GL n' ZHat} {τ' : Γ →* GL m' ZHat} {A' : Matrix n' m' ℚ} {B' : Matrix m' n' ℚ}

lemma Extract.refl : Extract ρ ρ 1 1 := by intro g p; simp

lemma Extract.plus (h : Extract ρ τ A B) (h' : Extract ρ' τ' A' B') :
    Extract (glSum.comp (ρ.prod ρ')) (glSum.comp (τ.prod τ'))
      (fromBlocks A 0 0 A') (fromBlocks B 0 0 B') := by
  intro g p
  simp only [realize_apply, MonoidHom.comp_apply, MonoidHom.prod_apply,
    map_glSum, glSum_val, fromBlocks_map, Matrix.map_zero, _root_.map_zero, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [← realize_apply, ← realize_apply (ρ := ρ'), h g p, h' g p]
  rfl

lemma Extract.tens (h : Extract ρ τ A B) (h' : Extract ρ' τ' A' B') :
    Extract (glTens.comp (ρ.prod ρ')) (glTens.comp (τ.prod τ'))
      (A ⊗ₖ A') (B ⊗ₖ B') := by
  intro g p
  simp only [realize_apply, MonoidHom.comp_apply, MonoidHom.prod_apply, map_glTens, glTens_val]
  rw [← realize_apply, ← realize_apply (ρ := ρ'), h g p, h' g p,
    mul_kronecker_mul, mul_kronecker_mul]
  refine congrArg₂ HMul.hMul (congrArg₂ HMul.hMul ?_ rfl) ?_
  all_goals ext i j; exact (_root_.map_mul (algebraMap ℚ ℂ) _ _).symm

lemma Extract.dual (h : Extract ρ τ A B) :
    Extract (glDual.comp ρ) (glDual.comp τ) Bᵀ Aᵀ := by
  intro g p
  have h₂ := congrArg transpose (h g⁻¹ p)
  rw [map_inv, map_inv, transpose_mul, transpose_mul, ← Matrix.mul_assoc] at h₂
  exact h₂

lemma eval_x_comp : TensorExpr.x.eval.comp ρ = ρ := rfl
lemma eval_one_comp : TensorExpr.one.eval.comp ρ = (1 : Γ →* GL Unit ZHat) := rfl

lemma eval_plus_comp (e f : TensorExpr) :
    (e.plus f).eval.comp ρ = glSum.comp ((e.eval.comp ρ).prod (f.eval.comp ρ)) :=
  MonoidHom.ext fun g => TensorExpr.eval_plus e f (ρ g)

lemma eval_tens_comp (e f : TensorExpr) :
    (e.tens f).eval.comp ρ = glTens.comp ((e.eval.comp ρ).prod (f.eval.comp ρ)) :=
  MonoidHom.ext fun g => TensorExpr.eval_tens e f (ρ g)

lemma eval_dual_comp (e : TensorExpr) :
    e.dual.eval.comp ρ = glDual.comp (e.eval.comp ρ) :=
  MonoidHom.ext fun g => TensorExpr.eval_dual e (ρ g)

/-- Given target and source, produce expression and witnessing matrices. -/
def tensorExtract [ERep n] [ERep m] (ρ : Γ →* GL n ZHat) (τ : Γ →* GL m ZHat) : ETask :=
  SOME e : TensorExpr, SOME A B, ensureE (Extract ρ (e.eval.comp τ) A B) (getE e ∧ₑ getE A ∧ₑ getE B)

end

set_option synthInstance.maxSize 512

theorem can_tensorExtract :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n]
      (m : Type) [DecidableEq m] [Fintype m] [ERep m]
      (Γ : Type) [Group Γ] (ρ : Γ →* GL n ZHat) (τ : Γ →* GL m ZHat),
      finData n ⟶ₑ finData m ⟶ₑ tensorExtract ρ τ ⟶ₑ
      INPUT e : TensorExpr, tensorExtract (e.eval.comp ρ) τ) := by
  eff_intro' n m Γ ρ τ
  eff_apply can_tensor_induction
  · rw [eval_x_comp]
    eff_change tensorExtract ρ τ
    eff
  · eff_use TensorExpr.one
    eff_use 1
    eff_use 1
    eff_split
    · eff
    rw [eval_one_comp, eval_one_comp]
    exact Extract.refl
  · eff_intro f f' ih ih'
    eff_obtain e A B h := ih
    eff_obtain e' A' B' h' := ih'
    eff_use e.plus e'
    eff_use fromBlocks A 0 0 A'
    eff_use fromBlocks B 0 0 B'
    eff_split
    · eff
    rw [eval_plus_comp, eval_plus_comp]
    exact h.plus h'
  · eff_intro f f' ih ih'
    eff_obtain e A B h := ih
    eff_obtain e' A' B' h' := ih'
    eff_use e.tens e'
    eff_use A ⊗ₖ A'
    eff_use B ⊗ₖ B'
    eff_split
    · eff
    rw [eval_tens_comp, eval_tens_comp]
    exact h.tens h'
  · eff_intro f ih
    eff_obtain e A B h := ih
    eff_use e.dual
    eff_use Bᵀ
    eff_use Aᵀ
    eff_split
    · eff
    rw [eval_dual_comp, eval_dual_comp]
    exact h.dual

theorem can_tensorRho :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n]
      (G : Type) [Group G] (ρ : G →* GL n ZHat),
      finData n ⟶ₑ rhoData ρ ⟶ₑ INPUT e : TensorExpr, rhoData (e.eval.comp ρ)) := by
  eff_intro n _ _ _ G _ ρ _ hr e k _
  eff_obtain l hl := hr k
  · eff
  eff_use l.map e.eval
  · eff
  intro C
  simp only [List.mem_map, hl, MonoidHom.comp_apply, TensorExpr.map_eval]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, rfl⟩

theorem TensorToolkit.assemblyStep [OracleToolkit] : TensorToolkit where
  extract := by
    eff_intro n _ _ _ m _ _ _ G _ ρ τ _ _ e A B h alg f
    eff_obtain e' A' B' h' := can_tensorExtract n m G ρ τ f
    · eff
    · eff
    · eff_use e
      eff_use A
      eff_use B
      eff_split
      · eff
      · exact h
    · eff
    eff_apply OracleToolkit.sandwich _ _ G (f.eval.comp ρ) (e'.eval.comp τ) A' B' h'.sandwich
    all_goals eff
  rho := can_tensorRho
  exactOf := by
    eff_intro' n G ρ e
    eff_apply OracleToolkit.exactOf _ G _
    · eff
    · eff_apply can_tensorRho n G ρ e
      all_goals eff
    · eff

end OAI.NumberTheory.Transcendence.MumfordTate.E
