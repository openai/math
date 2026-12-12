module

public import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Ordered products on tuples

We collect lemmas about products in a possibly noncommutative ring
over a tuple indexed by `Fin n`. Also contractions with tensors.
Use `MultilinearMap.mkPiAlgebraFin` for multilinearity.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

variable {n : ℕ} {A B I : Type*}

/-- Ordered product of a tuple, index zero on the left. -/
def tupleProd [Monoid A] (x : Fin n → A) := (List.ofFn x).prod

section

variable [Monoid A]

@[simp] lemma tupleProd_zero (x : Fin 0 → A) : tupleProd x = 1 := by simp [tupleProd]

lemma tupleProd_succ (x : Fin (n+1) → A) :
    tupleProd x = x 0 * tupleProd (fun i => x i.succ) := by
  simp [tupleProd, List.ofFn_succ]

lemma tupleProd_succ' (x : Fin (n+1) → A) :
    tupleProd x = tupleProd (fun i => x i.castSucc) * x (Fin.last n) := by
  unfold tupleProd; rw [List.ofFn_succ']; simp

@[simp] lemma tupleProd_const (a : A) : tupleProd (fun _ : Fin n => a) = a ^ n := by
  simp [tupleProd]

lemma map_tupleProd [Monoid B] {F : Type*} [FunLike F A B] [MonoidHomClass F A B]
    (f : F) (x : Fin n → A) : f (tupleProd x) = tupleProd (fun i => f (x i)) := by
  simp [tupleProd, map_list_prod, Function.comp_def]


lemma commute_tupleProd {a : A} (x : Fin n → A) (h : ∀ i, Commute a (x i)) :
    Commute a (tupleProd x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tupleProd_succ]
    exact (h 0).mul_right (ih _ (fun i => h i.succ))

lemma tupleProd_mul (x y : Fin n → A) (h : ∀ i j, Commute (x i) (y j)) :
    tupleProd (fun i => x i * y i) = tupleProd x * tupleProd y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tupleProd_succ, tupleProd_succ x, tupleProd_succ y,
      ih _ _ (fun i j => h i.succ j.succ)]
    rw [mul_assoc, (commute_tupleProd _ (fun i => (h i.succ 0).symm)).left_comm, mul_assoc]

/-- Agreement after multiplying by a common prefix.
For example, in a differential form `dz ∧ ∏ dt_i`, each `dt_i`
can be replaced by a form equal to it modulo `dz`. -/
lemma tupleProd_congr_after (a : A) (x y : Fin n → A) (h : ∀ i, a * x i = a * y i)
    (hm : ∀ i, ∃ b, a * y i = b * a) :
    a * tupleProd x = a * tupleProd y := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨b, hb⟩ := hm 0
    rw [tupleProd_succ, tupleProd_succ, ← mul_assoc, h, ← mul_assoc a, hb, mul_assoc,
      ih _ _ (fun i => h i.succ) (fun i => hm i.succ), mul_assoc]

end


lemma tupleProd_eq_prod [CommMonoid A] (x : Fin n → A) :
    tupleProd x = ∏ i, x i :=
  Fin.prod_ofFn x

variable [Semiring A] [Fintype I]

lemma tupleProd_sum (x : Fin n → I → A) :
    tupleProd (fun i => ∑ j, x i j) = ∑ b : Fin n → I, tupleProd (fun i => x i (b i)) :=
  (MultilinearMap.mkPiAlgebraFin ℕ n A).map_sum x

lemma tupleProd_smul {R : Type*} [CommSemiring R] [Algebra R A]
    (c : Fin n → R) (x : Fin n → A) :
    tupleProd (fun i => c i • x i) = (∏ i, c i) • tupleProd x :=
  (MultilinearMap.mkPiAlgebraFin R n A).map_smul_univ c x

/-- Contract an array of coefficients with tuples of tensors.
Multiply coefficient on left, then tuple indices in increasing order. -/
def tensorSum (a : (Fin n → I) → A) (x : Fin n → I → A) :=
  ∑ b, a b * tupleProd (fun i => x i (b i))

lemma map_tensorSum [Semiring B] {F : Type*} [FunLike F A B] [RingHomClass F A B]
    (f : F) (a : (Fin n → I) → A) (x : Fin n → I → A) :
    f (tensorSum a x) = tensorSum (fun b => f (a b)) (fun i j => f (x i j)) := by
  simp [tensorSum, map_tupleProd]


variable {R : Type*} [CommSemiring R] [Algebra R A]

/-- Equivariance. The coefficient and coordinate transformations
cancel on contraction. -/
lemma tensorSum_transform (g : Fin n → I → I → R)
    {a a' : (Fin n → I) → A} {x x' : Fin n → I → A}
    (ha : ∀ b, a b = ∑ c : Fin n → I, (∏ i, g i (b i) (c i)) • a' c)
    (hx : ∀ i j, ∑ k, g i k j • x i k = x' i j) :
    tensorSum a x = tensorSum a' x' := by
  unfold tensorSum
  simp_rw [ha, Finset.sum_mul, smul_mul_assoc, ← mul_smul_comm]
  rw [Finset.sum_comm]
  simp_rw [← hx, tupleProd_sum, tupleProd_smul, Finset.mul_sum]

lemma tensorSum_simple (a : A) (c x : Fin n → I → A)
    (h : ∀ i j k l, Commute (c i j) (x k l)) :
    tensorSum (fun b => a * tupleProd (fun i => c i (b i))) x =
      a * tupleProd (fun i => ∑ k, c i k * x i k) := by
  unfold tensorSum
  rw [tupleProd_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_assoc, tupleProd_mul _ _ (fun i j => h ..)]

end OAI.NumberTheory.Transcendence
