module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Restrict
public import OAI.NumberTheory.Transcendence.Groups.Affine.Twist

/-!
# System group generators

The generators `X.gen` of a system's group are the holonomies `X.T` and
comparison jumps `X.jump` at automorphisms fixing the base. We record
formulas with respect to tensor operations and set up a way of reading
all these generators from other systems.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-! ## GL operations -/

lemma twist_glSum (σ : GalC) (x : GL n ℂ) (y : GL m ℂ) :
    twist σ (glSum (x, y)) = glSum (twist σ x, twist σ y) :=
  map_glSum σ.toRingHom x y

lemma twist_glTens (σ : GalC) (x : GL n ℂ) (y : GL m ℂ) :
    twist σ (glTens (x, y)) = glTens (twist σ x, twist σ y) :=
  map_glTens σ.toRingHom x y

lemma twist_glDual (σ : GalC) (x : GL n ℂ) :
    twist σ (glDual x) = glDual (twist σ x) :=
  map_glDual σ.toRingHom x

lemma twist_glReindex (σ : GalC) (e : n ≃ m) (x : GL n ℂ) :
    twist σ (glReindex e x) = glReindex e (twist σ x) :=
  map_glReindex σ.toRingHom e x

lemma TensorExpr.twist_eval (σ : GalC) (e : TensorExpr) (x : GL n ℂ) :
    twist σ (e.eval x) = e.eval (twist σ x) :=
  e.map_eval σ.toRingHom x

namespace RSys

variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable (X : RSys K I n) (Y : RSys K I m)

/-! ## Jumps and generators under system operations -/

@[simp]
lemma trivialSys_jump (σ) :
    (trivialSys K I n).jump σ = 1 := by
  simp [jump]

@[simp]
lemma unit_jump (σ) :
    (unit K I).jump σ = 1 := by
  simp [jump]

@[simp]
lemma sum_jump (σ) :
    (X.sum Y).jump σ = glSum (X.jump σ, Y.jump σ) := by
  unfold jump
  rw [sum_P, twist_glSum, ← map_inv, ← map_mul]
  rfl

@[simp]
lemma tens_jump (σ) :
    (X.tens Y).jump σ = glTens (X.jump σ, Y.jump σ) := by
  unfold jump
  rw [tens_P, twist_glTens, ← map_inv, ← map_mul]
  rfl

@[simp]
lemma dual_jump (σ) :
    X.dual.jump σ = glDual (X.jump σ) := by
  unfold jump
  rw [dual_P, twist_glDual, ← map_inv, ← map_mul]

@[simp]
lemma eval_jump (e : TensorExpr) (σ) :
    (X.eval e).jump σ = e.eval (X.jump σ) := by
  unfold jump
  rw [eval_P, TensorExpr.twist_eval, ← map_inv, ← map_mul]

@[simp]
lemma reindex_jump (e : n ≃ m) (σ) :
    (X.reindex e).jump σ = glReindex e (X.jump σ) := by
  unfold jump
  rw [reindex_P, twist_glReindex, ← map_inv, ← map_mul]

@[simp]
lemma trivialSys_gen (i) :
    (trivialSys K I n).gen i = 1 := by
  cases i
  · rfl
  · exact trivialSys_jump ..

@[simp]
lemma unit_gen (i) :
    (unit K I).gen i = 1 := by
  cases i
  · rfl
  · exact unit_jump ..

@[simp]
lemma sum_gen (i) :
    (X.sum Y).gen i = glSum (X.gen i, Y.gen i) := by
  cases i
  · rfl
  · exact sum_jump ..

@[simp]
lemma tens_gen (i) :
    (X.tens Y).gen i = glTens (X.gen i, Y.gen i) := by
  cases i
  · rfl
  · exact tens_jump ..

@[simp]
lemma dual_gen (i) :
    X.dual.gen i = glDual (X.gen i) := by
  cases i
  · rfl
  · exact dual_jump ..

@[simp]
lemma eval_gen (e : TensorExpr) (i) :
    (X.eval e).gen i = e.eval (X.gen i) := by
  cases i
  · rfl
  · exact eval_jump ..

@[simp]
lemma reindex_gen (e : n ≃ m) (i) :
    (X.reindex e).gen i = glReindex e (X.gen i) := by
  cases i
  · rfl
  · exact reindex_jump ..

@[simp]
lemma jump_refl : X.jump (.refl _) = 1 := by simp [jump]

lemma jump_trans (σ τ : GalC) :
    X.jump (σ.trans τ) = X.jump τ * twist τ (X.jump σ) := by
  simp only [jump, twist_trans, twist_mul, twist_inv, mul_assoc, mul_inv_cancel_left]

lemma jump_symm (σ : GalC) :
    X.jump σ.symm = twist σ.symm (X.jump σ)⁻¹ := by
  simp [jump]

@[simp]
lemma jump_one : X.jump 1 = 1 := X.jump_refl

lemma jump_mul (σ τ : GalC) :
    X.jump (σ * τ) = X.jump σ * twist σ (X.jump τ) :=
  X.jump_trans τ σ

lemma jump_inv (σ : GalC) :
    X.jump σ⁻¹ = twist σ⁻¹ (X.jump σ)⁻¹ :=
  X.jump_symm σ

lemma P_mul_jump (σ : GalC) :
    X.P * X.jump σ = twist σ X.P := by
  rw [jump, mul_inv_cancel_left]

lemma changeFrames_jump {b d : GL n ℂ} (hb : IsRationalPoint ℚ b)
    (hd : IsRationalPoint K d) {σ : GalC} (hσ : Fixes σ K) :
    (X.changeFrames b d).jump σ = b * X.jump σ * b⁻¹ := by
  simp only [jump, changeFrames_P, twist_mul, twist_inv, hd _ hσ, hb _ (.rat _),
    _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

lemma changeFrames_gen {b d : GL n ℂ} (hb : IsRationalPoint ℚ b)
    (hd : IsRationalPoint K d) (i : Gen K I) :
    (X.changeFrames b d).gen i = b * X.gen i * b⁻¹ := by
  cases i with
  | inl _ => rfl
  | inr σ => exact X.changeFrames_jump hb hd σ.property

/-- Generator index restriction. -/
def Gen.res (hKL : K ≤ L) (r : J → I) : Gen L J → Gen K I :=
  Sum.map r (fun σ => ⟨σ, σ.property.weaken hKL⟩)

@[simp]
lemma Gen.res_inl (hKL : K ≤ L) (r : J → I) (j : J) :
    Gen.res hKL r (.inl j) = .inl (r j) := rfl

@[simp]
lemma Gen.res_inr (hKL : K ≤ L) (r : J → I) (σ : {σ : GalC // Fixes σ L}) :
    Gen.res hKL r (.inr σ) = .inr ⟨σ, σ.property.weaken hKL⟩ := rfl

lemma restrict_gen (hKL : K ≤ L) (r : J → I) (i : Gen L J) :
    (X.restrict L r).gen i = X.gen (Gen.res hKL r i) := by
  cases i <;> rfl

/-! ## Reading generators from slots -/

/-- All generators of `X` are read from slots of `U`, in the given coordinates,
according to `r`. Thus `X` carries in a sense less structure than `U`, though
the base fields and comparison matrices may differ. -/
structure Reads (r : Gen K I → J) (U : RSys L J n) (X : RSys K I n) : Prop where
  read (i) : U.T (r i) = X.gen i

variable {X Y} {r : Gen K I → J} {U : RSys L J n} {V : RSys L J m}

namespace Reads

lemma inl (h : Reads r U X) (i) :
    U.T (r (.inl i)) = X.T i :=
  h.read (.inl i)

lemma inr (h : Reads r U X) (σ : GalC) (hσ : Fixes σ K) :
    U.T (r (.inr ⟨σ, hσ⟩)) = X.jump σ :=
  h.read (.inr ⟨σ, hσ⟩)

lemma group_le (h : Reads r U X) : X.group ≤ U.group :=
  X.group_minimal U.zClosed_group U.definedOver_group fun i =>
    h.read i ▸ U.T_mem_group (r i)

lemma trivialSys :
    Reads r (trivialSys L J n) (trivialSys K I n) where
  read i := by rw [trivialSys_T, trivialSys_gen]

lemma unit :
    Reads r (unit L J) (unit K I) where
  read i := by rw [unit_T, unit_gen]

lemma sum (h : Reads r U X) (h' : Reads r V Y) :
    Reads r (U.sum V) (X.sum Y) where
  read i := by rw [sum_T, sum_gen, h.read, h'.read]

lemma tens (h : Reads r U X) (h' : Reads r V Y) :
    Reads r (U.tens V) (X.tens Y) where
  read i := by rw [tens_T, tens_gen, h.read, h'.read]

lemma dual (h : Reads r U X) :
    Reads r U.dual X.dual where
  read i := by rw [dual_T, dual_gen, h.read]

lemma eval (h : Reads r U X) (e : TensorExpr) :
    Reads r (U.eval e) (X.eval e) where
  read i := by rw [eval_T, eval_gen, h.read]

lemma reindex (h : Reads r U X) (e : n ≃ m) :
    Reads r (U.reindex e) (X.reindex e) where
  read i := by rw [reindex_T, reindex_gen, h.read]

lemma changeFrames (h : Reads r U X) {b d : GL n ℂ}
    (hb : IsRationalPoint ℚ b) (hd : IsRationalPoint K d) (d') :
    Reads r (U.changeFrames b d') (X.changeFrames b d) where
  read i := by rw [changeFrames_T, changeFrames_gen _ hb hd, h.read]

variable {M : IntermediateField ℚ ℂ} {A : Type*}

lemma restrict (h : Reads r U X) (hKM : K ≤ M) (s : A → I) :
    Reads (r ∘ Gen.res hKM s) U (X.restrict M s) where
  read i := by rw [restrict_gen _ hKM, Function.comp_apply, h.read]

lemma trans {s : Gen M A → I} {Y : RSys M A n}
    (h : Reads r U X) (h' : Reads s X Y) :
    Reads (fun i => r (.inl (s i))) U Y where
  read i := (h.inl _).trans (h'.read i)

lemma restrict_iff (M : IntermediateField ℚ ℂ) (s : A → J) (r : Gen K I → A) :
    Reads r (U.restrict M s) X ↔ Reads (s ∘ r) U X :=
  ⟨fun h => ⟨h.read⟩, fun h => ⟨h.read⟩⟩

lemma congr_T {W : RSys M A n} {s : Gen K I → A} (h : Reads r U X)
    (hw : ∀ i, W.T (s i) = U.T (r i)) :
    Reads s W X where
  read i := (hw i).trans (h.read i)

end Reads

end RSys

end OAI.NumberTheory.Transcendence.Groups
