module

public import OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers.Ring
public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tables
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Automation for ordinary ring/field operations -/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers

open Polytime

@[pt_rule 20]
theorem ring_natCast : CanPT (ALLP (K : Type*) [Ring K] [PRep K], RingOps K ⟶ₚ
    ALLP n : ℕ, Bits n ⟶ₚ Get (n : K)) := by
  pt_intro K _ _ _ n _
  pt_have : Get (n : ℤ)
  · pt_split
    · pt_false
      simp
    · simp; pt
  rw [← Int.cast_natCast]
  pt

private theorem static_bits : CanPT (ALLP n, Static n ⟶ₚ Bits n) := by
  have h (bs : List Bool) : CanPT (Get bs) := by
    induction bs with
    | nil => pt
    | cons b bs ih => cases b <;> pt
  exact byStatic fun n => h n.bits

@[pt_rule 20]
theorem ring_zero : CanPT (ALLP (K : Type*) [Ring K] [PRep K],
    RingOps K ⟶ₚ Get (0 : K)) := by
  pt_intro K _ _ _
  rw [← Nat.cast_zero]
  pt [static_bits]

@[pt_rule 20]
theorem ring_one : CanPT (ALLP (K : Type*) [Ring K] [PRep K],
    RingOps K ⟶ₚ Get (1 : K)) := by
  pt_intro K _ _ _
  rw [← Nat.cast_one]
  pt [static_bits]

@[pt_rule 20]
theorem ring_ofNat : CanPT (ALLP (K : Type*) [Ring K] [PRep K], RingOps K ⟶ₚ
    ALLP (n : ℕ) [n.AtLeastTwo], Static n ⟶ₚ Get (OfNat.ofNat n : K)) := by
  pt_intro K _ _ _ n _ _
  pt_change Get (n : K)
  pt [static_bits]

@[pt_rule 20]
theorem ring_sub : CanPT (ALLP (K : Type*) [Ring K] [PRep K], RingOps K ⟶ₚ
    INPUTP a b : K, Get (a-b)) := by
  pt_intro K _ _ _ a b
  rw [sub_eq_add_neg]
  pt

@[pt_rule 20]
theorem field_div : CanPT (ALLP (K : Type*) [Field K] [PRep K], FieldOps K ⟶ₚ
    INPUTP a b : K, Get (a/b)) := by
  pt_intro K _ _ _ a b
  rw [div_eq_mul_inv]
  pt

@[pt_rule 20]
theorem field_ratCast : CanPT (ALLP (K : Type*) [Field K] [PRep K], FieldOps K ⟶ₚ
    INPUTP q : ℚ, Get (q : K)) := by
  pt_intro K _ _ _ (q, h)
  rw [Rat.cast_def]
  pt_rep at h
  pt

@[pt_rule]
theorem scalar_nat : CanPT (ALLP (K : Type*) [Ring K] [PRep K], RingOps K ⟶ₚ
    ALLP n : ℕ, Bits n ⟶ₚ Get (algebraMap ℕ K n)) := by
  pt_intro K _ _ _ n _
  rw [eq_natCast]
  pt

@[pt_rule]
theorem scalar_int : CanPT (ALLP (K : Type*) [Ring K] [PRep K], RingOps K ⟶ₚ
    INPUTP z : ℤ, Get (algebraMap ℤ K z)) := by
  pt_intro K _ _ _ z
  rw [eq_intCast]
  pt

@[pt_rule]
theorem scalar_rat : CanPT (ALLP (K : Type*) [Field K] [Algebra ℚ K] [PRep K], FieldOps K ⟶ₚ
    INPUTP q : ℚ, Get (algebraMap ℚ K q)) := by
  pt_intro K _ _ _ _ q
  rw [eq_ratCast]
  pt

@[pt_rule]
theorem scalar_self : CanPT (ALLP (K : Type*) [CommSemiring K] [PRep K],
    INPUTP a : K, Get (algebraMap K K a)) := by
  pt_intro K _ _ a
  pt_change Get a
  pt

@[pt_rule 20]
theorem ring_smul : CanPT (ALLP (K : Type*) [Ring K] [PRep K] (R : Type*) [CommSemiring R]
    [Algebra R K], RingOps K ⟶ₚ ALLP r : R,
    Get (algebraMap R K r) ⟶ₚ INPUTP x : K, Get (r • x)) := by
  pt_intro K _ _ R _ _ _ r _ x
  rw [Algebra.smul_def]
  pt

example : CanPT (ALLP (K : Type*) [Field K] [PRep K], GoodField K ⟶ₚ
    INPUTP (z : ℤ) (q : ℚ) (a : K),
    Get ((a - (q : K)) • (z • (1 / 17 : K)))) := by pt

/-! ## Pointwise operations -/

@[pt_rule]
theorem pi_zero : CanPT (ALLP (ι : Type*) [PRep ι]
    (K : ι → Type*) [∀ i, Zero (K i)] [∀ i, PRep (K i)],
    EnumP ι ⟶ₚ
    (INPUTP (i : ι), Get (0 : K i)) ⟶ₚ
    Get (0 : ∀ i, K i)) := by
  pt_intro ι _ K _ _ _ _
  pt_change Get (fun i => (0 : K i))
  pt

@[pt_rule]
theorem pi_one : CanPT (ALLP (ι : Type*) [PRep ι]
    (K : ι → Type*) [∀ i, One (K i)] [∀ i, PRep (K i)],
    EnumP ι ⟶ₚ
    (INPUTP (i : ι), Get (1 : K i)) ⟶ₚ
    Get (1 : ∀ i, K i)) := by
  pt_intro ι _ K _ _ _ _
  pt_change Get (fun i => (1 : K i))
  pt

@[pt_rule]
theorem pi_neg : CanPT (ALLP (ι : Type*) [PRep ι]
    (K : ι → Type*) [∀ i, Neg (K i)] [∀ i, PRep (K i)],
    EnumP ι ⟶ₚ EqP ι ⟶ₚ
    (INPUTP (i : ι) (x : K i), Get (-x)) ⟶ₚ
    INPUTP x : (∀ i, K i), Get (-x)) := by
  pt_intro ι _ K _ _ _ _ _ x
  pt_change Get (fun i => (-x i))
  pt

@[pt_rule]
theorem pi_inv : CanPT (ALLP (ι : Type*) [PRep ι]
    (K : ι → Type*) [∀ i, Inv (K i)] [∀ i, PRep (K i)],
    EnumP ι ⟶ₚ EqP ι ⟶ₚ
    (INPUTP (i : ι) (x : K i), Get (x)⁻¹) ⟶ₚ
    INPUTP x : (∀ i, K i), Get (x)⁻¹) := by
  pt_intro ι _ K _ _ _ _ _ x
  pt_change Get (fun i => (x i)⁻¹)
  pt

@[pt_rule]
theorem pi_add : CanPT (ALLP (ι : Type*) [PRep ι]
    (K : ι → Type*) [∀ i, Add (K i)] [∀ i, PRep (K i)],
    EnumP ι ⟶ₚ EqP ι ⟶ₚ
    (INPUTP (i : ι) (x y : K i), Get (x + y)) ⟶ₚ
    INPUTP x y : (∀ i, K i), Get (x + y)) := by
  pt_intro ι _ K _ _ _ _ _ x y
  pt_change Get (fun i => (x i + y i))
  pt

@[pt_rule]
theorem pi_sub : CanPT (ALLP (ι : Type*) [PRep ι]
    (K : ι → Type*) [∀ i, Sub (K i)] [∀ i, PRep (K i)],
    EnumP ι ⟶ₚ EqP ι ⟶ₚ
    (INPUTP (i : ι) (x y : K i), Get (x - y)) ⟶ₚ
    INPUTP x y : (∀ i, K i), Get (x - y)) := by
  pt_intro ι _ K _ _ _ _ _ x y
  pt_change Get (fun i => (x i - y i))
  pt

@[pt_rule]
theorem pi_mul : CanPT (ALLP (ι : Type*) [PRep ι]
    (K : ι → Type*) [∀ i, Mul (K i)] [∀ i, PRep (K i)],
    EnumP ι ⟶ₚ EqP ι ⟶ₚ
    (INPUTP (i : ι) (x y : K i), Get (x * y)) ⟶ₚ
    INPUTP x y : (∀ i, K i), Get (x * y)) := by
  pt_intro ι _ K _ _ _ _ _ x y
  pt_change Get (fun i => (x i * y i))
  pt

@[pt_rule]
theorem pi_div : CanPT (ALLP (ι : Type*) [PRep ι]
    (K : ι → Type*) [∀ i, Div (K i)] [∀ i, PRep (K i)],
    EnumP ι ⟶ₚ EqP ι ⟶ₚ
    (INPUTP (i : ι) (x y : K i), Get (x / y)) ⟶ₚ
    INPUTP x y : (∀ i, K i), Get (x / y)) := by
  pt_intro ι _ K _ _ _ _ _ x y
  pt_change Get (fun i => (x i / y i))
  pt

@[pt_rule]
theorem pi_smul : CanPT (ALLP (ι : Type*) [PRep ι] (R : Type*)
    (K : ι → Type*) [∀ i, SMul R (K i)] [∀ i, PRep (K i)] (r : R),
    EnumP ι ⟶ₚ EqP ι ⟶ₚ
    (INPUTP (i : ι) (x : K i), Get (r • x)) ⟶ₚ
    INPUTP x : (∀ i, K i), Get (r • x)) := by
  pt_intro ι _ R K _ _ r _ _ _ x
  pt_change Get (fun i => (r • x i))
  pt

@[pt_rule]
theorem pi_pow : CanPT (ALLP (ι : Type*) [PRep ι] (R : Type*)
    (K : ι → Type*) [∀ i, Pow (K i) R] [∀ i, PRep (K i)] (r : R),
    EnumP ι ⟶ₚ EqP ι ⟶ₚ
    (INPUTP (i : ι) (x : K i), Get (x ^ r)) ⟶ₚ
    INPUTP x : (∀ i, K i), Get (x ^ r)) := by
  pt_intro ι _ R K _ _ r _ _ _ x
  pt_change Get (fun i => (x i ^ r))
  pt

@[pt_rule]
theorem matrix_zero : CanPT (ALLP (ι : Type*) [PRep ι] (κ : Type*) [PRep κ]
    (K : Type*) [Zero K] [PRep K],
    EnumP ι ⟶ₚ EnumP κ ⟶ₚ
    (Get (0 : K)) ⟶ₚ
    Get (0 : Matrix ι κ K)) := by
  pt_intro ι _ κ _ K _ _ _ _ _
  pt_change Get (Matrix.of fun (_ : ι) (_ : κ) => (0 : K))
  pt

@[pt_rule]
theorem matrix_neg : CanPT (ALLP (ι : Type*) [PRep ι] (κ : Type*) [PRep κ]
    (K : Type*) [Neg K] [PRep K],
    EnumP ι ⟶ₚ EnumP κ ⟶ₚ EqP ι ⟶ₚ EqP κ ⟶ₚ
    (INPUTP x : K, Get (-x)) ⟶ₚ
    INPUTP x : Matrix ι κ K, Get (-x)) := by
  pt_intro ι _ κ _ K _ _ _ _ _ _ _ x
  pt_change Get (Matrix.of fun i j => (-x i j))
  pt

@[pt_rule]
theorem matrix_add : CanPT (ALLP (ι : Type*) [PRep ι] (κ : Type*) [PRep κ]
    (K : Type*) [Add K] [PRep K],
    EnumP ι ⟶ₚ EnumP κ ⟶ₚ EqP ι ⟶ₚ EqP κ ⟶ₚ
    (INPUTP x y : K, Get (x + y)) ⟶ₚ
    INPUTP x y : Matrix ι κ K, Get (x + y)) := by
  pt_intro ι _ κ _ K _ _ _ _ _ _ _ x y
  pt_change Get (Matrix.of fun i j => (x i j + y i j))
  pt

@[pt_rule]
theorem matrix_sub : CanPT (ALLP (ι : Type*) [PRep ι] (κ : Type*) [PRep κ]
    (K : Type*) [Sub K] [PRep K],
    EnumP ι ⟶ₚ EnumP κ ⟶ₚ EqP ι ⟶ₚ EqP κ ⟶ₚ
    (INPUTP x y : K, Get (x - y)) ⟶ₚ
    INPUTP x y : Matrix ι κ K, Get (x - y)) := by
  pt_intro ι _ κ _ K _ _ _ _ _ _ _ x y
  pt_change Get (Matrix.of fun i j => (x i j - y i j))
  pt

@[pt_rule]
theorem matrix_smul : CanPT (ALLP (ι : Type*) [PRep ι] (κ : Type*) [PRep κ]
    (R : Type*) (K : Type*) [SMul R K] [PRep K] (r : R),
    EnumP ι ⟶ₚ EnumP κ ⟶ₚ EqP ι ⟶ₚ EqP κ ⟶ₚ
    (INPUTP x : K, Get (r • x)) ⟶ₚ
    INPUTP x : Matrix ι κ K, Get (r • x)) := by
  pt_intro ι _ κ _ R K _ _ r _ _ _ _ _ x
  pt_change Get (Matrix.of fun i j => (r • x i j))
  pt

@[pt_rule]
theorem pi_sum : CanPT (ALLP (ι : Type*) [PRep ι]
    (K : ι → Type*) [∀ i, AddMonoid (K i)] [∀ i, PRep (K i)],
    EnumP ι ⟶ₚ EqP ι ⟶ₚ
    (INPUTP (i : ι) (l : List (K i)), Get l.sum) ⟶ₚ
    INPUTP l : List (∀ i, K i), Get l.sum) := by
  pt_intro ι _ K _ _ _ _ _ l
  pt_via (fun i : ι => (l.map fun x => x i).sum)
  · pt
  · exact funext fun i => (map_list_sum (Pi.evalAddMonoidHom K i) l).symm

@[pt_rule]
theorem pi_prod : CanPT (ALLP (ι : Type*) [PRep ι]
    (K : ι → Type*) [∀ i, Monoid (K i)] [∀ i, PRep (K i)],
    EnumP ι ⟶ₚ EqP ι ⟶ₚ
    (INPUTP (i : ι) (l : List (K i)), Get l.prod) ⟶ₚ
    INPUTP l : List (∀ i, K i), Get l.prod) := by
  pt_intro ι _ K _ _ _ _ _ l
  pt_via (fun i : ι => (l.map fun x => x i).prod)
  · pt
  · exact funext fun i => (map_list_prod (Pi.evalMonoidHom K i) l).symm

@[pt_rule]
theorem matrix_sum : CanPT (ALLP (ι : Type*) [PRep ι] (κ : Type*) [PRep κ]
    (K : Type*) [AddMonoid K] [PRep K],
    EnumP ι ⟶ₚ EnumP κ ⟶ₚ EqP ι ⟶ₚ EqP κ ⟶ₚ
    (INPUTP l : List K, Get l.sum) ⟶ₚ
    INPUTP l : List (Matrix ι κ K), Get l.sum) := by
  pt_intro ι _ κ _ K _ _ _ _ _ _ _
  pt_change (INPUTP l : List (ι → κ → K), Get l.sum)
  pt

@[pt_rule]
theorem pi_single : CanPT (ALLP (ι : Type*) [PRep ι] [DecidableEq ι]
    (K : ι → Type*) [∀ i, Zero (K i)] [∀ i, PRep (K i)],
    EnumP ι ⟶ₚ EqP ι ⟶ₚ (INPUTP i : ι, Get (0 : K i)) ⟶ₚ
    INPUTP (i : ι) (x : K i), Get (Pi.single i x : ∀ i, K i)) := by
  pt_intro ι _ _ K _ _ _ _ _ i x
  pt_change Get (Function.update (0 : ∀ i, K i) i x)
  pt

open Matrix

@[pt_rule]
theorem matrix_diagonal : CanPT (ALLP (ι : Type*) [PRep ι] [DecidableEq ι]
    (K : Type*) [Zero K] [PRep K],
    EnumP ι ⟶ₚ EqP ι ⟶ₚ Get (0 : K) ⟶ₚ
    INPUTP d : ι → K, Get (diagonal d)) := by
  unfold diagonal
  pt

@[pt_rule]
theorem matrix_one : CanPT (ALLP (ι : Type*) [PRep ι] [DecidableEq ι]
    (K : Type*) [Zero K] [One K] [PRep K],
    EnumP ι ⟶ₚ EqP ι ⟶ₚ Get (0 : K) ⟶ₚ Get (1 : K) ⟶ₚ
    Get (1 : Matrix ι ι K)) := by
  pt_intro ι _ _ K _ _ _ _ _ _ _
  pt_change Get (diagonal (fun _ : ι => (1 : K)))
  pt

@[pt_rule]
theorem matrix_updateRow : CanPT (ALLP (ι : Type*) [PRep ι] (κ : Type*) [PRep κ] [DecidableEq ι]
    (K : Type*) [PRep K],
    EnumP ι ⟶ₚ EnumP κ ⟶ₚ EqP ι ⟶ₚ EqP κ ⟶ₚ
    INPUTP (A : Matrix ι κ K) (i : ι) (v : κ → K), Get (A.updateRow i v)) := by
  pt_intro ι _ κ _ _ K _ _ _ _ _ A i v
  pt_via (Matrix.of fun k j => if k = i then v j else A k j)
  · pt
  · ext k j; rw [updateRow_apply]; rfl

@[pt_rule]
theorem matrix_updateCol : CanPT (ALLP (ι : Type*) [PRep ι] (κ : Type*) [PRep κ] [DecidableEq κ]
    (K : Type*) [PRep K],
    EnumP ι ⟶ₚ EnumP κ ⟶ₚ EqP ι ⟶ₚ EqP κ ⟶ₚ
    INPUTP (A : Matrix ι κ K) (j : κ) (v : ι → K), Get (A.updateCol j v)) := by
  pt_intro ι _ κ _ _ K _ _ _ _ _ A j v
  pt_via (Matrix.of fun i k => if k = j then v i else A i k)
  · pt
  · ext i k; rw [updateCol_apply]; rfl

@[pt_rule]
theorem matrix_single : CanPT (ALLP (ι : Type*) [PRep ι] [DecidableEq ι]
    (κ : Type*) [PRep κ] [DecidableEq κ] (K : Type*) [Zero K] [PRep K],
    EnumP ι ⟶ₚ EnumP κ ⟶ₚ EqP ι ⟶ₚ EqP κ ⟶ₚ Get (0 : K) ⟶ₚ
    INPUTP (i : ι) (j : κ) (x : K), Get (Matrix.single i j x)) := by
  unfold Matrix.single
  pt

/-! ## Determinant and adjugate -/

@[pt_rule]
theorem determinantPT : CanPT (ALLP (K : Type*) [CommRing K] [PRep K],
    GoodRing K ⟶ₚ ALLP (ι : Type*) [PRep ι] [Fintype ι] [DecidableEq ι],
    EnumP ι ⟶ₚ EqP ι ⟶ₚ INPUTP A : Matrix ι ι K, Get A.det) := by
  pt_intro K _ _ _ ι _ _ _ _ _ A
  pt_obtain n e := enum_equiv ι
  · pt
  · pt
  rw [← det_submatrix_equiv_self e.symm]
  pt

@[pt_rule]
theorem adjugatePT : CanPT (ALLP (K : Type*) [CommRing K] [PRep K],
    GoodRing K ⟶ₚ ALLP (ι : Type*) [PRep ι] [Fintype ι] [DecidableEq ι],
    EnumP ι ⟶ₚ EqP ι ⟶ₚ INPUTP A : Matrix ι ι K, Get A.adjugate) := by
  pt_intro K _ _ _ ι _ _ _ _ _ A
  pt_apply matrixPT
  · pt
  · pt
  pt_intro i j
  rw [adjugate_apply]
  pt

@[pt_rule]
theorem matrix_inv : CanPT (ALLP (K : Type*) [Field K] [PRep K],
    GoodField K ⟶ₚ ALLP (ι : Type*) [PRep ι] [Fintype ι] [DecidableEq ι],
    EnumP ι ⟶ₚ EqP ι ⟶ₚ INPUTP A : Matrix ι ι K, Get A⁻¹) := by
  pt_intro K _ _ _ ι _ _ _ _ _ A
  rw [inv_def, Ring.inverse_eq_inv]
  pt

end OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers
