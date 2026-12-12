module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs
public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-!
# Reindexing and tensor isomorphisms

`RSys.reindex` API, including canonical reindexings for tensor operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

/-! ## Reindexing and tensor operations -/

section gl

variable {R n m k n' m' : Type*} [CommRing R]
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq k] [Fintype k]
variable [DecidableEq n'] [Fintype n'] [DecidableEq m'] [Fintype m']
variable (x : GL n R) (y : GL m R) (z : GL k R)
variable (e : n ≃ n') (f : m ≃ m')

@[simp] lemma glReindex_refl : glReindex (Equiv.refl _) x = x := rfl

lemma glReindex_trans (g : n' ≃ k) :
    glReindex (e.trans g) x = glReindex g (glReindex e x) := rfl

@[simp] lemma glReindex_symm_apply (e : n ≃ n') :
    glReindex e.symm (glReindex e x) = x :=
  (glReindex e).symm_apply_apply _

@[simp] lemma glReindex_apply_symm (e : n' ≃ n) :
    glReindex e (glReindex e.symm x) = x :=
  (glReindex e).apply_symm_apply _

lemma glReindex_sumCongr :
    glReindex (Equiv.sumCongr e f) (glSum (x, y)) =
      glSum (glReindex e x, glReindex f y) := by
  ext i j
  cases i <;> cases j <;> rfl

lemma glReindex_sumComm :
    glReindex (Equiv.sumComm n m) (glSum (x, y)) = glSum (y, x) := by
  ext i j
  cases i <;> cases j <;> rfl

lemma glReindex_sumAssoc :
    glReindex (Equiv.sumAssoc n m k) (glSum (glSum (x, y), z)) =
      glSum (x, glSum (y, z)) := by
  ext i j
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> rfl

lemma glReindex_sumEmpty [IsEmpty m] :
    glReindex (Equiv.sumEmpty n m) (glSum (x, y)) = x := rfl

lemma glReindex_emptySum [IsEmpty n] :
    glReindex (Equiv.emptySum n m) (glSum (x, y)) = y := rfl

lemma glReindex_prodCongr :
    glReindex (Equiv.prodCongr e f) (glTens (x, y)) =
      glTens (glReindex e x, glReindex f y) := rfl

lemma glReindex_prodComm :
    glReindex (Equiv.prodComm n m) (glTens (x, y)) = glTens (y, x) := by
  ext ⟨i', i⟩ ⟨j', j⟩
  exact _root_.mul_comm (x.val i j) (y.val i' j')

lemma glReindex_prodAssoc :
    glReindex (Equiv.prodAssoc n m k) (glTens (glTens (x, y), z)) =
      glTens (x, glTens (y, z)) := by
  ext ⟨i, i', i''⟩ ⟨j, j', j''⟩
  exact _root_.mul_assoc (x.val i j) (y.val i' j') (z.val i'' j'')

lemma glReindex_prodPUnit :
    glReindex (Equiv.prodPUnit n) (glTens (x, (1 : GL PUnit R))) = x := by
  ext i j
  simp

lemma glReindex_punitProd :
    glReindex (Equiv.punitProd n) (glTens ((1 : GL PUnit R), x)) = x := by
  ext i j
  simp

lemma glReindex_sumProdDistrib :
    glReindex (Equiv.sumProdDistrib n m k) (glTens (glSum (x, y), z)) =
      glSum (glTens (x, z), glTens (y, z)) := by
  ext i j
  cases i <;> cases j <;> simp

lemma glReindex_prodSumDistrib :
    glReindex (Equiv.prodSumDistrib n m k) (glTens (x, glSum (y, z))) =
      glSum (glTens (x, y), glTens (x, z)) := by
  ext i j
  cases i <;> cases j <;> simp

lemma glReindex_glDual : glReindex e (glDual x) = glDual (glReindex e x) := rfl

lemma glDual_glSum : glDual (glSum (x, y)) = glSum (glDual x, glDual y) := by
  ext i j
  cases i <;> cases j <;> rfl

lemma glDual_glTens : glDual (glTens (x, y)) = glTens (glDual x, glDual y) := rfl

end gl

variable {n m k n' m' : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq k] [Fintype k]
variable [DecidableEq n'] [Fintype n'] [DecidableEq m'] [Fintype m']

namespace TensorExpr

/-- The reindexing induced on the interpretation of a tensor expression. -/
def idxCongr (e : n ≃ n') (u : TensorExpr) : u.idx n ≃ u.idx n' :=
  TensorExpr.rec (motive := fun v => v.idx n ≃ v.idx n')
    e (.refl Unit) (fun _ _ i j => .sumCongr i j) (fun _ _ i j => .prodCongr i j)
      (fun _ i => i) u

lemma glReindex_eval {R : Type*} [CommRing R] (x : GL n R) (e : n ≃ n') (u : TensorExpr) :
    glReindex (u.idxCongr e) (u.eval x) = u.eval (glReindex e x) := by
  induction u with
  | x => rfl
  | one => rfl
  | plus u v ih jh =>
    rw [eval_plus, eval_plus, ← ih, ← jh]
    exact glReindex_sumCongr ..
  | tens u v ih jh =>
    rw [eval_tens, eval_tens, ← ih, ← jh]
    exact glReindex_prodCongr ..
  | dual u ih => rw [eval_dual, eval_dual, ← ih]; rfl

end TensorExpr

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I k)
variable (e : n ≃ n') (f : m ≃ m')

@[simp] lemma reindex_refl : X.reindex (.refl _) = X := rfl

lemma reindex_trans (g : n' ≃ k) : X.reindex (e.trans g) = (X.reindex e).reindex g := rfl

@[simp] lemma reindex_reindex_symm : (X.reindex e).reindex e.symm = X := by
  rw [← reindex_trans, Equiv.self_trans_symm, reindex_refl]

@[simp] lemma reindex_symm_reindex (e : n' ≃ n) :
    (X.reindex e.symm).reindex e = X :=
  X.reindex_reindex_symm e.symm

lemma reindex_eq_iff_eq_reindex_symm (e : n ≃ m) :
    X.reindex e = Y ↔ X = Y.reindex e.symm :=
  ⟨fun h => by rw [← h, reindex_reindex_symm], fun h => by rw [h, reindex_symm_reindex]⟩

lemma reindex_sumCongr :
    (X.sum Y).reindex (Equiv.sumCongr e f) = (X.reindex e).sum (Y.reindex f) :=
  RSys.ext (glReindex_sumCongr ..) (funext fun _ => glReindex_sumCongr ..)

lemma reindex_sumComm :
    (X.sum Y).reindex (Equiv.sumComm n m) = Y.sum X :=
  RSys.ext (glReindex_sumComm ..) (funext fun _ => glReindex_sumComm ..)

lemma reindex_sumAssoc :
    ((X.sum Y).sum Z).reindex (Equiv.sumAssoc n m k) = X.sum (Y.sum Z) :=
  RSys.ext (glReindex_sumAssoc ..) (funext fun _ => glReindex_sumAssoc ..)

lemma reindex_sumEmpty [IsEmpty m] :
    (X.sum Y).reindex (Equiv.sumEmpty n m) = X :=
  RSys.ext (glReindex_sumEmpty ..) (funext fun _ => glReindex_sumEmpty ..)

lemma reindex_emptySum [IsEmpty n] :
    (X.sum Y).reindex (Equiv.emptySum n m) = Y :=
  RSys.ext (glReindex_emptySum ..) (funext fun _ => glReindex_emptySum ..)

lemma reindex_prodCongr :
    (X.tens Y).reindex (Equiv.prodCongr e f) = (X.reindex e).tens (Y.reindex f) :=
  RSys.ext (glReindex_prodCongr ..) (funext fun _ => glReindex_prodCongr ..)

lemma reindex_prodComm :
    (X.tens Y).reindex (Equiv.prodComm n m) = Y.tens X :=
  RSys.ext (glReindex_prodComm ..) (funext fun _ => glReindex_prodComm ..)

lemma reindex_prodAssoc :
    ((X.tens Y).tens Z).reindex (Equiv.prodAssoc n m k) = X.tens (Y.tens Z) :=
  RSys.ext (glReindex_prodAssoc ..) (funext fun _ => glReindex_prodAssoc ..)

lemma reindex_prodPUnit :
    (X.tens (unit K I)).reindex (Equiv.prodPUnit n) = X :=
  RSys.ext (glReindex_prodPUnit ..) (funext fun _ => glReindex_prodPUnit ..)

lemma reindex_punitProd :
    ((unit K I).tens X).reindex (Equiv.punitProd n) = X :=
  RSys.ext (glReindex_punitProd ..) (funext fun _ => glReindex_punitProd ..)

lemma reindex_sumProdDistrib :
    ((X.sum Y).tens Z).reindex (Equiv.sumProdDistrib n m k) = (X.tens Z).sum (Y.tens Z) :=
  RSys.ext (glReindex_sumProdDistrib ..) (funext fun _ => glReindex_sumProdDistrib ..)

lemma reindex_prodSumDistrib :
    (X.tens (Y.sum Z)).reindex (Equiv.prodSumDistrib n m k) = (X.tens Y).sum (X.tens Z) :=
  RSys.ext (glReindex_prodSumDistrib ..) (funext fun _ => glReindex_prodSumDistrib ..)

lemma reindex_dual :
    X.dual.reindex e = (X.reindex e).dual := rfl

lemma reindex_eval (u : TensorExpr) :
    (X.eval u).reindex (u.idxCongr e) = (X.reindex e).eval u :=
  RSys.ext (u.glReindex_eval ..) (funext fun _ => u.glReindex_eval ..)

lemma reindex_changeFrames (b d) :
    (X.changeFrames b d).reindex e =
      (X.reindex e).changeFrames (glReindex e b) (glReindex e d) := by
  simp [RSys.ext_iff, funext_iff]

@[simp] lemma reindex_trivialSys :
    (trivialSys K I n).reindex e = trivialSys K I n' := by
  simp [RSys.ext_iff, funext_iff]

@[simp] lemma dual_dual : X.dual.dual = X := rfl

@[simp] lemma dual_unit : (unit K I).dual = unit K I := by
  simp [RSys.ext_iff, funext_iff]

lemma dual_sum : (X.sum Y).dual = X.dual.sum Y.dual :=
  RSys.ext (glDual_glSum ..) (funext fun _ => glDual_glSum ..)

lemma dual_tens : (X.tens Y).dual = X.dual.tens Y.dual := rfl

@[simp] lemma dual_trivialSys :
    (trivialSys K I n).dual = trivialSys K I n := by
  simp [RSys.ext_iff, funext_iff]

lemma dual_eval (u : TensorExpr) :
    (X.eval u).dual = X.dual.eval u := by
  induction u with
  | x => rfl
  | one => exact dual_unit
  | plus _ _ ih jh => rw [eval_plus, dual_sum, ih, jh, eval_plus]
  | tens _ _ ih jh => rw [eval_tens, dual_tens, ih, jh, eval_tens]
  | dual _ ih => rw [eval_dual, ih, eval_dual]

/-! ## The reindexing morphism -/

open MatrixApprox

lemma dR_reindex :
    X.dR (X.reindex e) (basisMap ℂ e) = basisMap ℂ e := by
  rw [dR, reindex_P, gl_mul_inv_eq, msq_glReindex]

lemma isHom_reindex : X.IsHom (X.reindex e) (basisMap ℂ e) where
  rat := fun σ _ => basisMap_map ℂ e σ
  rat_dR := by
    rw [dR_reindex]
    exact fun σ _ => basisMap_map ℂ e σ
  comm _ := msq_glReindex ..

lemma reindex_dR (g : Matrix m n ℂ) :
    (X.reindex e).dR (Y.reindex f) (Matrix.reindex f e g) =
      Matrix.reindex f e (X.dR Y g) := by
  simp [dR]

variable {X Y} in
lemma IsHom.reindex {g : Matrix m n ℂ} (h : X.IsHom Y g) :
    (X.reindex e).IsHom (Y.reindex f) (Matrix.reindex f e g) where
  rat σ hσ := congrArg (Matrix.reindex f e) (h.rat σ hσ)
  rat_dR := by
    rw [reindex_dR]
    exact fun σ hσ => congrArg (Matrix.reindex f e) (h.rat_dR σ hσ)
  comm i := by simp [h.comm]

lemma reindex_subquotient : (X.reindex e).Subquotient X :=
  ⟨.of n, X, _, _, X.isHom_reindex (.refl n), (mbij_basisMap _).1,
    X.isHom_reindex e, (mbij_basisMap _).2⟩

lemma subquotient_reindex : X.Subquotient (X.reindex e) := by
  simpa using (X.reindex e).reindex_subquotient e.symm

variable {p : Pred K I}

lemma Pred.TensorClosed.reindex (h : p.TensorClosed) {X : RSys K I n} (hx : p X)
    (e : n ≃ n') : p (X.reindex e) :=
  h.subquotient hx (X.reindex_subquotient e)

lemma Pred.TensorClosed.reindex_iff (h : p.TensorClosed) :
    p (X.reindex e) ↔ p X :=
  ⟨fun hx => h.subquotient hx (X.subquotient_reindex e), fun hx => h.reindex hx e⟩

end RSys
end OAI.NumberTheory.Transcendence.Groups
