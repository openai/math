module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Blend
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Powering sampler

Modulo L>0, pick a unit uniformly. Lift to a positive exponent,
randomizing further along an initial stretch of the progression.
Averages for finite orders dividing L thus reduce to averages
over reduced residue systems modulo those orders.
-/

@[expose] public section

noncomputable section

open Function Filter Finset
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature


namespace Sampler

abbrev UnitsAt (n : ℕ) := (ZMod n)ˣ

def index {n} (u : UnitsAt n) := (u : ZMod n).val

variable {n L R : ℕ} {z : Circle}

theorem index_lt [NeZero n] (u : UnitsAt n) : index u < n := ZMod.val_lt _

theorem idx_inj [NeZero n] : Injective (index (n := n)) :=
  fun _ _ h => Units.ext (ZMod.val_injective _ h)

def root (z : Circle) (u : UnitsAt n) := z ^ index u

theorem inject [NeZero n] (o : orderOf z = n) : Injective (root (n := n) z) := by
  subst n
  exact fun i j e => idx_inj (pow_injOn_Iio_orderOf (index_lt i) (index_lt j) e)

theorem order (o : orderOf z = n) (u : UnitsAt n) : orderOf (root z u) = n := by
  subst n
  exact (ZMod.val_coe_unit_coprime u).symm.orderOf_pow

theorem root_mul (o : orderOf z = n) (a b : UnitsAt n) :
    root z (a*b) = root z a ^ index b := by
  subst n
  rw [root,index,Units.val_mul,ZMod.val_mul,pow_mod_orderOf,pow_mul]; rfl

/-- L modulus; randomized further by a second number in [0,R]. -/
abbrev Tickets (L R : ℕ) := UnitsAt L × Fin (R+1)

def step (p : Tickets L R) := index p.1 + L * (p.2.val + 1)

variable [NeZero L]

theorem pos (p : Tickets L R) : 0 < step p := by
  unfold step
  have : 0 < L := NeZero.pos _
  positivity


theorem reduce (o : orderOf z = n) (d : n ∣ L) (p : Tickets L R) :
    z ^ step p = root z (ZMod.unitsMap d p.1) := by
  subst n
  rw [root,index,ZMod.unitsMap_val,ZMod.cast_eq_val,ZMod.val_natCast,pow_mod_orderOf]
  rw [step,pow_add,pow_mul,orderOf_dvd_iff_pow_eq_one.mp d,one_pow,mul_one]; rfl

theorem separate (hz : z ≠ 1) (condition : orderOf z = 0 ∨ orderOf z ∣ L) (p : Tickets L R) :
    z ^ step p ≠ 1 := by
  rcases condition with h|h
  · rw [Ne,← orderOf_dvd_iff_pow_eq_one,h,zero_dvd_iff]
    exact (pos p).ne'
  rw [reduce rfl h,Ne,← orderOf_eq_one_iff,order rfl]
  exact fun e => hz (orderOf_eq_one_iff.mp e)

private theorem push {A B : Type} [Fintype A] [Fintype B] [Group A] [Group B] (g : A →* B)
    (h : Surjective g) (F : B → ℝ) :
    𝔼 a, F (g a) = 𝔼 b, F b := by
  have one (b) : 𝔼 a, F (g a * b) = 𝔼 a, F (g a) := by
    obtain ⟨a,rfl⟩ := h b
    exact Fintype.expect_equiv (Equiv.mulRight a) _ _ (fun i => congrArg F (map_mul g i a).symm)
  have two (a) : 𝔼 b, F (g a * b) = 𝔼 b, F b :=
    Fintype.expect_equiv (Equiv.mulLeft (g a)) _ _ (fun _ => rfl)
  simpa [one,two] using (expect_comm univ univ (fun b a => F (g a * b)))


theorem split (F : Tickets L R → ℝ) : 𝔼 p, F p = 𝔼 u, 𝔼 i, F (u,i) := by
  simpa using expect_product univ univ F

theorem finite [NeZero n] (o : orderOf z = n) (d : n ∣ L) (R) (F : Circle → ℝ) :
    𝔼 p : Tickets L R, F (z ^ step p) =
    𝔼 u : UnitsAt n, F (root z u) := by
  rw [split]
  simp_rw [reduce o d,Fintype.expect_const]
  exact push (ZMod.unitsMap d) (ZMod.unitsMap_surjective d) (fun u => F (root z u))

end Sampler

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
