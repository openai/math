module

public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Gen
import OAI.NumberTheory.Transcendence.Groups.RSys.Reindex

/-!
# Twists, generators and tensor-closed classes
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

lemma twist_smul_gl (σ : GalC) (u : ℂˣ) (g : GL n ℂ) :
    twist σ (u • g) = twist σ u • twist σ g :=
  gl_map_smul ..

lemma twist_gl1 (σ : GalC) (g : GL Unit ℂ) :
    twist σ (gl1 g) = gl1 (twist σ g) := rfl

lemma twist_gl1_symm (σ : GalC) (u : ℂˣ) :
    twist σ (gl1.symm u) = gl1.symm (twist σ u) := rfl

namespace RSys

variable (X : RSys K I n) (t : RSys K I Unit)

@[simp] lemma lineTwist_jump (σ) :
    (X.lineTwist t).jump σ = gl1 (t.jump σ) • X.jump σ := by
  rw [jump, jump, jump, lineTwist_P, gl_smul_inv, twist_smul_gl,
    gl_smul_mul_smul, twist_gl1, map_mul, map_inv]

@[simp] lemma linePow_jump (a : ℤ) (σ) :
    (t.linePow a).jump σ = t.jump σ ^ a := by
  rw [jump, jump, linePow_P, twist_zpow, ← inv_zpow]
  exact (Commute.mul_zpow (gl_unit_comm (t.P⁻¹) (twist σ t.P)) a).symm

@[simp] lemma tateTwist_jump (a : ℤ) (σ) :
    (X.tateTwist t a).jump σ = (gl1 (t.jump σ) ^ a) • X.jump σ := by
  rw [tateTwist, lineTwist_jump, linePow_jump, map_zpow]

@[simp] lemma lineTwist_gen (i) :
    (X.lineTwist t).gen i = gl1 (t.gen i) • X.gen i := by
  cases i
  · rfl
  · exact lineTwist_jump ..

@[simp] lemma linePow_gen (a : ℤ) (i) :
    (t.linePow a).gen i = t.gen i ^ a := by
  cases i
  · rfl
  · exact linePow_jump ..

@[simp] lemma tateTwist_gen (a : ℤ) (i) :
    (X.tateTwist t a).gen i = (gl1 (t.gen i) ^ a) • X.gen i := by
  rw [tateTwist, lineTwist_gen, linePow_gen, map_zpow]

lemma restrict_lineTwist (r : J → I) :
    (X.lineTwist t).restrict L r = (X.restrict L r).lineTwist (t.restrict L r) := rfl

lemma restrict_linePow (a : ℤ) (r : J → I) :
    (t.linePow a).restrict L r = (t.restrict L r).linePow a := rfl

lemma restrict_tateTwist (a : ℤ) (r : J → I) :
    (X.tateTwist t a).restrict L r = (X.restrict L r).tateTwist (t.restrict L r) a := rfl

lemma reindex_lineTwist (e : n ≃ m) :
    (X.lineTwist t).reindex e = (X.reindex e).lineTwist t := rfl

lemma reindex_tateTwist (e : n ≃ m) (a : ℤ) :
    (X.tateTwist t a).reindex e = (X.reindex e).tateTwist t a := rfl

lemma changeFrames_lineTwist (b d : GL n ℂ) :
    (X.lineTwist t).changeFrames b d = (X.changeFrames b d).lineTwist t := by
  simp [RSys.ext_iff, funext_iff, gl_mul_smul, gl_smul_mul]

lemma changeFrames_tateTwist (b d : GL n ℂ) (a : ℤ) :
    (X.tateTwist t a).changeFrames b d = (X.changeFrames b d).tateTwist t a :=
  changeFrames_lineTwist ..

variable {X t}

namespace Reads

variable {U : RSys L J n} {s : RSys L J Unit} {r : Gen K I → J}

lemma lineTwist (h : Reads r U X) (ht : Reads r s t) :
    Reads r (U.lineTwist s) (X.lineTwist t) where
  read i := by rw [lineTwist_T, lineTwist_gen, ht.read, h.read]

lemma linePow (ht : Reads r s t) (a : ℤ) :
    Reads r (s.linePow a) (t.linePow a) where
  read i := by rw [linePow_T, linePow_gen, ht.read]

lemma tateTwist (h : Reads r U X) (ht : Reads r s t) (a : ℤ) :
    Reads r (U.tateTwist s a) (X.tateTwist t a) :=
  h.lineTwist (ht.linePow a)

end Reads

namespace Pred.TensorClosed

variable {p : Pred K I}

lemma lineTwist (h : p.TensorClosed) (hx : p X) (ht : p t) : p (X.lineTwist t) := by
  rw [lineTwist_eq_tens]
  exact h.reindex (h.tens hx ht) _

lemma linePow (h : p.TensorClosed) (ht : p t) (a : ℤ) : p (t.linePow a) := by
  induction a using Int.induction_on with
  | zero => rw [linePow_zero]; exact h.unit
  | succ i ih => rw [linePow_add, linePow_one]; exact h.lineTwist ih ht
  | pred i ih =>
    rw [sub_eq_add_neg, linePow_add, linePow_neg_one]
    exact h.lineTwist ih (h.dual ht)

lemma tateTwist (h : p.TensorClosed) (hx : p X) (ht : p t) (a : ℤ) :
    p (X.tateTwist t a) :=
  h.lineTwist hx (h.linePow ht a)

end Pred.TensorClosed

end RSys
end OAI.NumberTheory.Transcendence.Groups
