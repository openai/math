module

public import OAI.NumberTheory.Transcendence.Eff.MatrixESA
public import OAI.NumberTheory.Transcendence.Eff.TensorSA
public import OAI.NumberTheory.Transcendence.Eff.Tensor

/-! # Effective semialgebraic GL tensor operations -/

public section

namespace OAI.NumberTheory.Transcendence.Effective

open Groups Matrix
open scoped Kronecker

variable [ESABase]

local macro "DIMS " xs:ident+ ", " t:term : term => do
  xs.foldrM (init := t) fun x t =>
    `(ALL ($x:ident : Type) [ERep $x] [Fintype $x] [DecidableEq $x], $t)

@[effect] lemma saSMul.units :
    Can (ECODE R Y, ALL [Monoid R] [SMul R Y],
      saSMul R Y ⟶ₑ saSMul Rˣ Y) := by
  eff_intro' R Y
  eff_unbox
  eff_change esa (fun z : Rˣ × Y => z.1.val • z.2)
  esa_eff

/-- Matrices acting on vectors. -/
@[effect 1100] lemma saSMul.matrixPi :
    Can (ECODE R, DIMS n, ALL [Semiring R],
      saAdd R ⟶ₑ saMul R ⟶ₑ finData n ⟶ₑ
      saSMul (Matrix n n R) (n → R)) := by
  eff_intro' R n
  eff_unbox
  simp only [Matrix.smul_eq_mulVec]
  esa_eff

namespace esa

@[effect] protected lemma glDual :
    Can (ECODE X R, DIMS n, ALL [CommRing R],
      SAINPUT f : X → GL n R, esa (fun x => glDual (f x))) := by
  eff_intro' X R n f
  eff_change esa (fun x => ((f x).invᵀ, (f x).valᵀ))
  esa_eff

@[effect] protected lemma glReindex :
    Can (ECODE X R, DIMS m n, ALL [CommRing R], INPUT e : m ≃ n,
      SAINPUT f : X → GL m R, esa (fun x => glReindex e (f x))) := by
  eff_intro' X R m n e f
  eff_change esa (fun x => (reindex e e (f x).val, reindex e e (f x).inv))
  esa_eff

@[effect] protected lemma glReindex_symm :
    Can (ECODE X R, DIMS m n, ALL [CommRing R], INPUT e : m ≃ n,
      SAINPUT f : X → GL n R, esa (fun x => (glReindex e).symm (f x))) := by
  eff_intro' X R m n e f
  eff_change esa (fun x => glReindex e.symm (f x))
  esa_eff

@[effect] protected lemma glSum :
    Can (ECODE X R, DIMS m n, ALL [CommRing R], saAdd R ⟶ₑ
      SAINPUT f : X → GL m R × GL n R, esa (fun x => glSum (f x))) := by
  eff_intro' X R m n f
  eff_change esa (fun x => (fromBlocks (f x).1.val 0 0 (f x).2.val,
    fromBlocks (f x).1.inv 0 0 (f x).2.inv))
  esa_eff

@[effect] protected lemma glTens :
    Can (ECODE X R, DIMS m n, ALL [CommRing R], saMul R ⟶ₑ
      SAINPUT f : X → GL m R × GL n R, esa (fun x => glTens (f x))) := by
  eff_intro' X R m n f
  eff_change esa (fun x => ((f x).1.val ⊗ₖ (f x).2.val,
    (f x).1.inv ⊗ₖ (f x).2.inv))
  esa_eff

@[effect] protected lemma glCopies :
    Can (ECODE X R, DIMS m n, ALL [CommRing R],
      saAdd R ⟶ₑ saMul R ⟶ₑ finData m ⟶ₑ
      SAINPUT f : X → GL n R, esa (fun x => glCopies m (f x))) := by
  eff_intro' X R m n f
  eff_change esa (fun x => glTens ((1 : GL m R), f x))
  esa_eff

@[effect] protected lemma glBlock :
    Can (ECODE X R, DIMS m, ALL [CommRing R] (d : m → Type)
      [∀ i, ERep (d i)] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)],
      saAdd R ⟶ₑ decEqE m ⟶ₑ SAINPUT f : X → ∀ i, GL (d i) R,
      esa (fun x => glBlock (f x))) := by
  eff_intro' X R m d f
  eff_change esa (fun x => (blockDiagonal' (fun i => (f x i).val),
    blockDiagonal' (fun i => (f x i).inv)))
  esa_eff

@[effect] lemma tensor_eval :
    Can (ECODE X R, DIMS n, ALL [CommRing R],
      saAdd R ⟶ₑ saMul R ⟶ₑ SAINPUT f : X → GL n R,
      INPUT t : TensorExpr, esa (fun x => t.eval (f x))) := by
  eff_intro' X R n f
  eff_apply can_tensor_induction
  · eff_change esa f
    eff
  · eff_change esa (fun _ : X => (1 : GL Unit R))
    esa_eff
  · eff_intro' t u
    eff_change esa (fun x => glSum (t.eval (f x), u.eval (f x)))
    esa_eff
  · eff_intro' t u
    eff_change esa (fun x => glTens (t.eval (f x), u.eval (f x)))
    esa_eff
  · eff_intro' t
    eff_change esa (fun x => glDual (t.eval (f x)))
    esa_eff

end esa

/-- Nonzero invariant vector? -/
example :
    Can (DIMS n, finData n ⟶ₑ
      INPUT t : TensorExpr,
      getE (∃ v : t.idx n → ℂ, v ≠ 0 ∧ ∀ g : GL n ℂ, t.eval g • v = v)) := by
  eff_intro' n t
  eff_apply esa.decide
  esa_eff

end OAI.NumberTheory.Transcendence.Effective
