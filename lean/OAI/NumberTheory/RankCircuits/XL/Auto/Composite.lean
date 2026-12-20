module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Batch
public import OAI.NumberTheory.RankCircuits.XL.Auto.Euler

/-!
# Composite-index operators

Here the secondary coefficient is q; apply to central-trivial representations
for unramified interpretation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace Hecke

variable (X : Type*) [AddCommGroup X] [DistribMulAction GA X]

def alg : Subalgebra ℤ (Module.End ℤ X) :=
  Algebra.adjoin ℤ (Set.range (fun q => HecL q ℤ))

instance : IsMulCommutative (alg X) := by
  unfold alg
  apply Algebra.isMulCommutative_adjoin
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
  intro _
  show (HecL p ℤ : Module.End ℤ X) * HecL q ℤ = HecL q ℤ * HecL p ℤ
  apply LinearMap.ext
  intro x
  exact Hec_comm p q x

def generator (q : Primes) : alg X :=
  ⟨HecL q ℤ,Algebra.subset_adjoin (Set.mem_range_self q)⟩

open scoped IsMulCommutative in
def polyTerm (n : ℕ) : alg X :=
  Euler.term (generator X) (fun q => q.val) n

def op (n : ℕ) : Module.End ℤ X := curtain (polyTerm X n).val

end Hecke

variable {X Y : Type*}
  [AddCommGroup X] [DistribMulAction GA X]
  [AddCommGroup Y] [DistribMulAction GA Y]

open Hecke

/-- Composite-index Hecke recursion (without central character). -/
def HecN (n : ℕ) : X → X := op X n

section
open scoped IsMulCommutative

lemma HecN_eq (n : ℕ) (x : X) :
    HecN n x = (Euler.term (generator X) (fun q => q.val) n).val x := by
  rw [HecN,op,curtain_eq,polyTerm]

@[simp] lemma HecN_zero_idx (x : X) : HecN 0 x = 0 := by rw [HecN_eq,Euler.term_zero]; rfl

@[simp] lemma HecN_one (x : X) : HecN 1 x = x := by rw [HecN_eq,Euler.term_one]; rfl

variable (q : Primes)

@[simp] lemma HecN_prime (x : X) : HecN q.val x = Hec q x := by rw [HecN_eq,Euler.term_prime]; rfl

lemma HecN_mul {m n : ℕ} (c : m.Coprime n) (x : X) :
    HecN (m*n) x = HecN m (HecN n x) := by
  rw [HecN_eq,HecN_eq,HecN_eq,Euler.term_mul _ _ c]; rfl

lemma HecN_comm (m n : ℕ) (x : X) :
    HecN m (HecN n x) = HecN n (HecN m x) := by
  simp_rw [HecN_eq]
  exact congrArg (fun u : alg X => u.val x) (mul_comm (polyTerm X m) (polyTerm X n))

lemma HecN_prime_mul (n : ℕ) (x : X) :
    HecN (q.val * n) x = Hec q (HecN n x) -
      if q.val ∣ n then q.val • HecN (n / q.val) x else 0 := by
  rw [HecN_eq,Euler.term_prime_mul,HecN_eq,HecN_eq]
  split
  · rw [Subalgebra.coe_sub,Subalgebra.coe_mul,Subalgebra.coe_mul]
    change _ - (↑q.val : Module.End ℤ X) _ = _
    rw [Module.End.natCast_apply]
    rfl
  · rfl

end

variable (n : ℕ)

@[simp] lemma HecN_zero : HecN n (0 : X) = 0 := map_zero (op X n)

@[simp] lemma HecN_add (x y : X) : HecN n (x+y) = HecN n x + HecN n y :=
  map_add (op X n) x y

@[simp] lemma HecN_sub (x y : X) : HecN n (x-y) = HecN n x - HecN n y :=
  map_sub (op X n) x y

@[simp] lemma HecN_neg (x : X) : HecN n (-x) = - HecN n x :=
  map_neg (op X n) x

lemma HecN_sum {ι : Type*} (s : Finset ι) (f : ι → X) :
    HecN n (∑ i ∈ s, f i) = ∑ i ∈ s, HecN n (f i) :=
  map_sum (op X n) f s

lemma Hec_HecN (q : Primes) (x : X) :
    Hec q (HecN n x) = HecN n (Hec q x) := by
  rw [← HecN_prime,HecN_comm,HecN_prime]

section

variable {F : Type*} [FunLike F X Y] [AddMonoidHomClass F X Y]

lemma map_HecN_of_Hec (f : F)
    (h : ∀ q : Primes, q.val ∣ n → ∀ x, f (Hec q x) = Hec q (f x))
    (x : X) : f (HecN n x) = HecN n (f x) := by
  induction n using Euler.induction with
  | zero => simp
  | one => simp
  | step q n _ i j =>
    rw [HecN_prime_mul,HecN_prime_mul,map_sub,h q (dvd_mul_right ..),
      i (fun p d => h p (dvd_mul_of_dvd_right d _))]
    split
    · next e =>
        rw [map_nsmul,j e (fun p d => h p (dvd_mul_of_dvd_right (d.trans (Nat.div_dvd_of_dvd e)) _))]
    · rw [map_zero]

lemma map_HecN (f : F) (h : ∀ (g : GA) (x : X), f (g • x) = g • f x) (x : X) :
    f (HecN n x) = HecN n (f x) :=
  map_HecN_of_Hec n f (fun q _ => map_Hec q f h) x

end

@[simp] lemma HecN_smul {R : Type*} [DistribSMul R X] [SMulCommClass GA R X]
    (r : R) (x : X) :
    HecN n (r • x) = r • HecN n x :=
  (map_HecN n (DistribSMul.toAddMonoidHom X r)
    (fun g y => (smul_comm g r y).symm) x).symm

def HecNL (R : Type*) [Semiring R] [Module R X] [SMulCommClass GA R X] :
    Module.End R X where
  toFun := HecN n
  map_add' := HecN_add n
  map_smul' := HecN_smul n

@[simp] lemma HecNL_apply (R : Type*) [Semiring R] [Module R X] [SMulCommClass GA R X]
    (x : X) : HecNL n R x = HecN n x := rfl

end OAI.NumberTheory.RankCircuits.XL.Auto
