module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Extracting operators on subquotients

If `X.Subquotient Y`, then each operator of `X` is obtained by multiplying
the corresponding operator of `Y` on left and right by rational matrices
independent of the operator. This applies simultaneously to *all*
endomorphisms of the complexified Betti fiber functor, e.g. any
noncommutative polynomial in slot operators.

Uses:
* continuous representation properties descend to subquotients
  (both multiplicativity and continuity).
* orbit-isogeny certificates can be transported along these explicit
  rational matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys
open Matrix

variable {K : IntermediateField ℚ ℂ} {I : Type*}

/-- A matrix on the complexified Betti space of each system. -/
abbrev Op (K : IntermediateField ℚ ℂ) (I : Type*) :=
  ∀ {n : Type} [DecidableEq n] [Fintype n], RSys K I n → Matrix n n ℂ

/-- Natural transformation of the complexified Betti fiber functor to itself. -/
structure Op.Natural (A : Op K I) : Prop where
  comm {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {X : RSys K I n} {Y : RSys K I m} {f : Matrix m n ℂ} :
    X.IsHom Y f → f * A X = A Y * f

variable {A B : Op K I}

namespace Op.Natural

theorem T (i : I) : Natural (K := K) (fun X => (X.T i).val) where
  comm h := h.comm i

theorem zero : Natural (K := K) (I := I) (fun _ => 0) where
  comm _ := by rw [Matrix.mul_zero, Matrix.zero_mul]

theorem one : Natural (K := K) (I := I) (fun _ => 1) where
  comm _ := by rw [Matrix.mul_one, Matrix.one_mul]

theorem add (hA : A.Natural) (hB : B.Natural) :
    Natural (fun X => A X + B X) where
  comm h := by rw [Matrix.mul_add, Matrix.add_mul, hA.comm h, hB.comm h]

theorem neg (hA : A.Natural) : Natural (fun X => -A X) where
  comm h := by rw [Matrix.mul_neg, Matrix.neg_mul, hA.comm h]

theorem sub (hA : A.Natural) (hB : B.Natural) :
    Natural (fun X => A X - B X) where
  comm h := by rw [Matrix.mul_sub, Matrix.sub_mul, hA.comm h, hB.comm h]

theorem mul (hA : A.Natural) (hB : B.Natural) :
    Natural (fun X => A X * B X) where
  comm h := by rw [← Matrix.mul_assoc, hA.comm h, Matrix.mul_assoc, hB.comm h, Matrix.mul_assoc]

theorem smul (hA : A.Natural) (c : ℂ) : Natural (fun X => c • A X) where
  comm h := by rw [Matrix.mul_smul, Matrix.smul_mul, hA.comm h]

theorem pow (hA : A.Natural) (k : ℕ) : Natural (fun X => A X ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact one
  | succ _ ih => simp only [pow_succ]; exact ih.mul hA

/-- Inverse of an invertible natural operator. -/
theorem inv
    (F : ∀ {n : Type} [DecidableEq n] [Fintype n], RSys K I n → GL n ℂ)
    (h : Natural (fun X => (F X).val)) :
    Natural (fun X => ((F X)⁻¹).val) where
  comm {n m _ _ _ _ X Y f} hf := by
    have aux := congrArg (fun a => ((F Y)⁻¹).val * (a * ((F X)⁻¹).val)) (h.comm hf)
    rw [Matrix.mul_assoc f, Units.mul_inv, Matrix.mul_one, Matrix.mul_assoc (F Y).val,
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at aux
    exact aux.symm

theorem T_inv (i : I) : Natural (K := K) (fun X => ((X.T i)⁻¹).val) :=
  inv (fun X => X.T i) (T i)

end Op.Natural

namespace Subquotient
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {X : RSys K I n} {Y : RSys K I m}

/-- All natural operators of `X` can be compressed from `Y` by the
same rational matrices. -/
theorem exists_sandwich (h : X.Subquotient Y) :
    ∃ (L : Matrix n m ℚ) (R : Matrix m n ℚ),
    ∀ {A : Op K I}, A.Natural →
      A X = L.map (algebraMap ℚ ℂ) * A Y * R.map (algebraMap ℚ ℂ) := by
  obtain ⟨u, Z, i, p, hi, hi', hp, hp'⟩ := h
  obtain ⟨i', hi'rat, hi'inv⟩ := hi.rat.exists_leftInverse hi'
  obtain ⟨p', hp'rat, hp'inv⟩ := hp.rat.exists_rightInverse hp'
  have hL : IsRationalPoint ℚ (p * i') := fun σ hσ => by
    rw [twist_matrix_mul, hp.rat σ hσ, hi'rat σ hσ]
  have hR : IsRationalPoint ℚ (i * p') := fun σ hσ => by
    rw [twist_matrix_mul, hi.rat σ hσ, hp'rat σ hσ]
  obtain ⟨L, hL⟩ := isRationalPoint_matrix_iff_range.mp hL
  obtain ⟨R, hR⟩ := isRationalPoint_matrix_iff_range.mp hR
  refine ⟨L, R, fun {A} hA => ?_⟩
  rw [hL, hR, Matrix.mul_assoc, ← Matrix.mul_assoc (A Y), ← hA.comm hi,
    Matrix.mul_assoc i, Matrix.mul_assoc, ← Matrix.mul_assoc i', hi'inv, Matrix.one_mul,
    ← Matrix.mul_assoc, hA.comm hp, Matrix.mul_assoc, hp'inv, Matrix.mul_one]

theorem exists_sandwich_T (h : X.Subquotient Y) :
    ∃ (L : Matrix n m ℚ) (R : Matrix m n ℚ), ∀ i,
      (X.T i).val = L.map (algebraMap ℚ ℂ) * (Y.T i).val * R.map (algebraMap ℚ ℂ) := by
  obtain ⟨L, R, hLR⟩ := h.exists_sandwich
  exact ⟨L, R, fun i => hLR (.T i)⟩

theorem op_eq (h : X.Subquotient Y) (hA : A.Natural) (hB : B.Natural) (hY : A Y = B Y) :
    A X = B X := by
  obtain ⟨L, R, hLR⟩ := h.exists_sandwich
  rw [hLR hA, hLR hB, hY]

theorem T_eq (h : X.Subquotient Y) {i j} (hY : Y.T i = Y.T j) :
    X.T i = X.T j :=
  Units.ext (h.op_eq (.T i) (.T j) (congrArg Units.val hY))

theorem T_one (h : X.Subquotient Y) {i} (hY : Y.T i = 1) : X.T i = 1 :=
  Units.ext (h.op_eq (.T i) .one (congrArg Units.val hY))

theorem T_mul (h : X.Subquotient Y) {i j k} (hY : Y.T k = Y.T i * Y.T j) :
    X.T k = X.T i * X.T j :=
  Units.ext (h.op_eq (.T k) (.mul (.T i) (.T j)) (congrArg Units.val hY))

theorem T_commute (h : X.Subquotient Y) {i j} (hY : Commute (Y.T i) (Y.T j)) :
    Commute (X.T i) (X.T j) :=
  Units.ext (h.op_eq (.mul (.T i) (.T j)) (.mul (.T j) (.T i)) (congrArg Units.val hY.eq))

theorem T_scalar (h : X.Subquotient Y) {i} {c : ℂˣ} (hY : Y.T i = c • 1) :
    X.T i = c • 1 :=
  Units.ext (h.op_eq (.T i) (.smul .one c.val) (congrArg Units.val hY))

end Subquotient

end OAI.NumberTheory.Transcendence.Groups.RSys
