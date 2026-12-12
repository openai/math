module

public import OAI.NumberTheory.Transcendence.Eff.TensorDefs
public import OAI.NumberTheory.Transcendence.Eff.Matrix

/-! # Effective tensor expressions

`eff_apply can_tensor_induction` for induction on a tensor expression input;
see also `eff_destruct!`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Groups Matrix

universe u v w

@[effect] theorem eff_tensor_code : Eff TensorExpr.code := by
  eff_intro e
  eff_change getE e
  eff

@[effect] theorem eff_tensor_x : Eff TensorExpr.x := by
  eff_change getE (0 : ℕ)
  eff

@[effect] theorem eff_tensor_one : Eff TensorExpr.one := by
  eff_change getE (1 : ℕ)
  eff

@[effect] theorem eff_tensor_plus : Eff TensorExpr.plus := by
  eff_intro e f
  eff_rep
  rw [TensorExpr.code]
  eff

@[effect] theorem eff_tensor_tens : Eff TensorExpr.tens := by
  eff_intro e f
  eff_rep
  rw [TensorExpr.code]
  eff

@[effect] theorem eff_tensor_dual : Eff TensorExpr.dual := by
  eff_intro e
  eff_rep
  rw [TensorExpr.code]
  eff

@[effect] theorem can_tensor_eq : Can (decEqE TensorExpr) := by
  eff_intro e f
  rw [← TensorExpr.code_injective.eq_iff]
  eff

@[effect] theorem can_tensor_enum : Can (enumerate TensorExpr) := by
  eff_enum_rel fun n e => e.code = n
  · exact TensorExpr.code_surjective
  · exact fun e => ⟨_, rfl⟩
  · eff
  · eff_intro n e h
    eff_rep
    rw [h]
    eff

@[effect] theorem splitOn_tensor :
    Can (INPUT e : TensorExpr, ALL A,
      eCase (ALL _ : e = .x, A) ⟶ₑ
      eCase (ALL _ : e = .one, A) ⟶ₑ
      eCase (INPUT f g : TensorExpr, ALL _ : e = .plus f g, A) ⟶ₑ
      eCase (INPUT f g : TensorExpr, ALL _ : e = .tens f g, A) ⟶ₑ
      eCase (INPUT f : TensorExpr, ALL _ : e = .dual f, A) ⟶ₑ
      splitOnE e A) := by
  eff_intro e A x o p t d
  eff_change A
  eff_cases hx : e = .x
  · eff
  · eff_apply x hx
  eff_cases ho : e = .one
  · eff
  · eff_apply o ho
  eff_obtain i hi :
    FIND i, e = Sum.elim (Function.uncurry TensorExpr.plus)
      (Sum.elim (Function.uncurry TensorExpr.tens) TensorExpr.dual) i
  · eff_search
    · cases e with
      | x => contradiction
      | one => contradiction
      | plus f g => exact ⟨.inl (f, g), rfl⟩
      | tens f g => exact ⟨.inr (.inl (f, g)), rfl⟩
      | dual f => exact ⟨.inr (.inr f), rfl⟩
    · eff
    · eff
  eff_destruct! i with [fg] [j]
  · eff_apply p fg.1 fg.2 hi <;> eff
  eff_destruct! j with [fg] [f]
  · eff_apply t fg.1 fg.2 hi <;> eff
  · eff_apply d f hi
    eff

/-- Induction principle for computations with input a tensor expression. -/
theorem can_tensor_induction :
    Can (ALL A : TensorExpr → ETask,
      A .x ⟶ₑ
      A .one ⟶ₑ
      (INPUT e f, A e ⟶ₑ A f ⟶ₑ A (.plus e f)) ⟶ₑ
      (INPUT e f, A e ⟶ₑ A f ⟶ₑ A (.tens e f)) ⟶ₑ
      (INPUT e, A e ⟶ₑ A (.dual e)) ⟶ₑ
      INPUT e, A e) := by
  eff_intro A x o p t d
  eff_rec ih on e => sizeOf e
  eff_destruct! e with [] [] [f g] [f g] [f]
  · eff_apply x
  · eff_apply o
  · eff_apply p f g
    · eff
    · eff
    · eff_apply ih f (by simp; omega)
      eff
    · eff_apply ih g (by simp)
      eff
  · eff_apply t f g
    · eff
    · eff
    · eff_apply ih f (by simp; omega)
      eff
    · eff_apply ih g (by simp)
      eff
  · eff_apply d f
    · eff
    · eff_apply ih f (by simp)
      eff

set_option synthInstance.maxSize 512

@[effect] theorem can_tensor_rec :
    Can (ALL (B : TensorExpr → Type u) [∀ e, ERep (B e)],
      getE (@TensorExpr.rec B)) := by
  eff_intro B _ x o p t d
  eff_apply can_tensor_induction
    (fun e => getE (@TensorExpr.rec B x o p t d e))
  all_goals eff

@[effect low] theorem can_tensor_idx :
    Can (ALL (n : FI) [ERep n], finData n ⟶ₑ
      INPUT e : TensorExpr, finData (e.idxFI n)) := by
  eff_intro n _ _
  eff_apply can_tensor_induction
  · eff_change finData n
    eff
  · eff_change finData Unit
    eff
  · eff_intro' e f
    eff_change finData (e.idxFI n ⊕ f.idxFI n)
    eff
  · eff_intro' e f
    eff_change finData (e.idxFI n × f.idxFI n)
    eff
  · eff_intro' e
    eff_change finData (e.idxFI n)
    eff

example : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    finData n ⟶ₑ INPUT e : TensorExpr, finData (e.idx n)) := by
  eff

@[effect] theorem can_glSum :
    Can (ALL (m : Type u) (n : Type v) (R : Type w)
      [ERep m] [ERep n] [ERep R]
      [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n] [CommRing R],
      getE (0 : R) ⟶ₑ getE (@glSum m n R _ _ _ _ _)) := by
  eff_intro' m n R x
  eff_change getE (fromBlocks x.1.val 0 0 x.2.val, fromBlocks x.1.inv 0 0 x.2.inv)
  eff

@[effect] theorem can_glTens :
    Can (ALL (m : Type u) (n : Type v) (R : Type w)
      [ERep m] [ERep n] [ERep R]
      [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n] [CommRing R],
      getE (fun x y : R => x * y) ⟶ₑ getE (@glTens m n R _ _ _ _ _)) := by
  eff_intro' m n R x
  eff_change getE (GeneralLinearGroup.kronecker x.1 x.2)
  eff

@[effect] theorem can_glDual :
    Can (ALL (n : Type u) (R : Type v)
      [ERep n] [ERep R] [Fintype n] [DecidableEq n] [CommRing R],
      getE (@glDual n R _ _ _)) := by
  eff_intro' n R x
  eff_change getE (x.invᵀ, x.valᵀ)
  eff

@[effect] theorem can_glReindex :
    Can (ALL (m : Type u) (n : Type v) (R : Type w)
      [ERep m] [ERep n] [ERep R]
      [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n] [CommRing R],
      getE (@glReindex m n R _ _ _ _ _)) := by
  eff_intro' m n R e
  eff_split
  · eff_intro x
    eff_change getE (reindex e e x.val, reindex e e x.inv)
    eff
  · eff_intro y
    eff_change getE (reindex e.symm e.symm y.val, reindex e.symm e.symm y.inv)
    eff

@[effect] theorem can_tensor_eval :
    Can (ALL (n : Type) (R : Type u) [ERep n] [ERep R] [DecidableEq n] [Fintype n] [CommRing R],
      getE (0 : R) ⟶ₑ mulOps R ⟶ₑ getE (@TensorExpr.eval n _ _ R _)) := by
  eff_intro' n R
  eff_apply can_tensor_induction (fun e => getE (e.eval (n := n) (R := R)))
  · eff_change getE (MonoidHom.id (GL n R))
    eff
  · eff_intro x
    eff_change getE (1 : GL Unit R)
    eff
  · eff_intro' e f x
    eff_change getE (glSum (e.eval x, f.eval x))
    eff
  · eff_intro' e f x
    eff_change getE (glTens (e.eval x, f.eval x))
    eff
  · eff_intro' e x
    eff_change getE (glDual (e.eval x))
    eff

@[effect] theorem can_matrix_smul_vec :
    Can (ALL (n : Type u) (R : Type v)
      [ERep n] [ERep R] [Fintype n] [DecidableEq n] [Semiring R],
      finData n ⟶ₑ addOps R ⟶ₑ getE (fun x y : R => x * y) ⟶ₑ
      smulOps (Matrix n n R) (n → R)) := by
  eff_intro' n R A v
  rw [Matrix.smul_eq_mulVec]
  eff

@[effect] theorem can_vecSumEquiv :
    Can (ALL (m : Type u) (n : Type v) (R : Type w)
      [ERep m] [ERep n] [ERep R] [CommRing R],
      getE (vecSumEquiv m n R)) := by
  eff_intro' m n R
  eff_split
  · eff_intro p
    eff_change getE (Sum.elim p.1 p.2)
    eff
  · eff_intro v
    eff_change getE (v ∘ Sum.inl, v ∘ Sum.inr)
    eff

@[effect] theorem can_vecTensor :
    Can (ALL (m : Type u) (n : Type v) (R : Type w)
      [ERep m] [ERep n] [ERep R] [CommRing R],
      getE (fun x y : R => x * y) ⟶ₑ getE (@vecTensor m n R _)) := by
  eff_intro' m n R x y i
  rw [vecTensor_apply]
  eff

example :
    Can (ALL (n : Type) (R : Type u) [ERep n] [ERep R] [DecidableEq n] [Fintype n] [CommRing R],
      finData n ⟶ₑ ringOps R ⟶ₑ INPUT e : TensorExpr,
      getE (fun (g : GL n R) (v : e.idx n → R) => (e.eval g) • v)) := by eff

end OAI.NumberTheory.Transcendence.Effective
