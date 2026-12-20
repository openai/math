module

public import Mathlib.Analysis.Normed.Group.Ultra
public import OAI.NumberTheory.RankCircuits.XL.Gal.GRep

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

variable {p : Nat.Primes}

/-- Casting p-adic integers into the algebraic closure. -/
abbrev ink (p : Nat.Primes) := algebraMap ℤ_[p] (QL p)

def IsInk (x : QL p) : Prop := ∃ a : ℤ_[p], ink p a = x

/-- Reduction agrees with a mod the maximal ideal. Implies integrality. -/
def Reduces (x : QL p) (a : ZMod p) : Prop := ‖x - (a.val : QL p)‖ < 1

lemma ink_norm (u : ℤ_[p]) : ‖ink p u‖ = ‖u‖ := by
  rw [ink, IsScalarTower.algebraMap_apply _ ℚ_[p], norm_algebraMap', PadicInt.algebraMap_apply]
  rfl

lemma ink_isometry (p : Nat.Primes) : Isometry (ink p) :=
  .of_dist_eq fun x y => by rw [dist_eq_norm, ← map_sub, ink_norm, dist_eq_norm]

lemma ink_injective (p : Nat.Primes) : Function.Injective (ink p) := (ink_isometry p).injective

lemma ink_continuous (p : Nat.Primes) : Continuous (ink p) := (ink_isometry p).continuous

lemma padic_zero_iff {z : ℤ_[p]} :
    PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

lemma padic_unit_iff {z : ℤ_[p]} : IsUnit z ↔ PadicInt.toZMod z ≠ 0 := by
  rw [PadicInt.isUnit_iff, Ne, padic_zero_iff, not_lt]
  exact ⟨Eq.ge, fun h => ((PadicInt.norm_le_one z).antisymm h)⟩

lemma ink_reduces_iff {u : ℤ_[p]} {a : ZMod p} :
    Reduces (ink p u) a ↔ PadicInt.toZMod u = a := by
  rw [Reduces, ← map_natCast (ink p) _, ← map_sub, ink_norm, ← padic_zero_iff,
    map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero]

lemma ink_reduces (u : ℤ_[p]) : Reduces (ink p u) (PadicInt.toZMod u) := ink_reduces_iff.mpr rfl

variable {x y : QL p} {a b : ZMod p}

lemma reduces_zero : Reduces x 0 ↔ ‖x‖ < 1 := by simp [Reduces]

namespace Reduces

open IsUltrametricDist

lemma of_near (h : Reduces x a) (hy : ‖y - x‖ < 1) : Reduces y a := by
  rw [Reduces, ← sub_add_sub_cancel y x _]
  exact (norm_add_le_max ..).trans_lt (max_lt hy h)

lemma close (h : Reduces x a) (k : Reduces y a) : ‖x - y‖ < 1 := by
  rw [← sub_add_sub_cancel x (a.val : QL p) y]
  exact (norm_add_le_max ..).trans_lt (max_lt h (by rw [norm_sub_rev]; exact k))

lemma unique (h : Reduces x a) (k : Reduces x b) : a = b := by
  have : Reduces (ink p (a.val : ℤ_[p])) b :=
    k.of_near (by rw [map_natCast, norm_sub_rev]; exact h)
  simpa using ink_reduces_iff.mp this

lemma near_ink (h : Reduces x a) : ‖x - ink p (a.val : ℤ_[p])‖ < 1 := by
  rw [map_natCast]
  exact h

lemma norm_le (h : Reduces x a) : ‖x‖ ≤ 1 := by
  rw [← sub_add_cancel x (ink p (a.val : ℤ_[p]))]
  exact (norm_add_le_max ..).trans (max_le h.near_ink.le (by rw [ink_norm]; exact PadicInt.norm_le_one _))

lemma norm_eq (h : Reduces x a) (hne : a ≠ 0) : ‖x‖ = 1 :=
  h.norm_le.eq_or_lt.resolve_right fun hlt => hne (h.unique (reduces_zero.mpr hlt))

lemma ne (h : Reduces x a) (hne : a ≠ 0) : x ≠ 0 :=
  norm_ne_zero_iff.mp ((h.norm_eq hne).trans_ne one_ne_zero)

protected lemma zero : Reduces (0 : QL p) 0 := reduces_zero.mpr (by simp)
protected lemma one : Reduces (1 : QL p) 1 := by simpa using ink_reduces (1 : ℤ_[p])
protected lemma natCast (n : ℕ) : Reduces (n : QL p) n := by simpa using ink_reduces (n : ℤ_[p])
protected lemma intCast (z : ℤ) : Reduces (z : QL p) z := by simpa using ink_reduces (z : ℤ_[p])

protected lemma add (h : Reduces x a) (k : Reduces y b) : Reduces (x + y) (a + b) := by
  refine ((ink_reduces_iff (u := (a.val : ℤ_[p]) + (b.val : ℤ_[p]))).mpr (by simp)).of_near ?_
  rw [map_add, add_sub_add_comm]
  exact (norm_add_le_max ..).trans_lt (max_lt h.near_ink k.near_ink)

protected lemma neg (h : Reduces x a) : Reduces (-x) (-a) := by
  refine ((ink_reduces_iff (u := -(a.val : ℤ_[p]))).mpr (by simp)).of_near ?_
  rw [map_neg, neg_sub_neg, norm_sub_rev]
  exact h.near_ink

protected lemma sub (h : Reduces x a) (k : Reduces y b) : Reduces (x - y) (a - b) := by
  simpa [sub_eq_add_neg] using h.add k.neg

protected lemma mul (h : Reduces x a) (k : Reduces y b) : Reduces (x * y) (a * b) := by
  refine ((ink_reduces_iff (u := (a.val : ℤ_[p]) * (b.val : ℤ_[p]))).mpr (by simp)).of_near ?_
  rw [map_mul, ← sub_add_sub_cancel _ (ink p (a.val : ℤ_[p]) * y), ← sub_mul, ← mul_sub]
  refine (norm_add_le_max ..).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) k.norm_le).trans_lt h.near_ink
  · rw [norm_mul, ink_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt k.near_ink

protected lemma pow (h : Reduces x a) (n : ℕ) : Reduces (x^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact .one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

protected lemma inv (h : Reduces x a) (hne : a ≠ 0) : Reduces x⁻¹ a⁻¹ := by
  have k : Reduces ((a⁻¹).val : QL p) a⁻¹ := by simp [Reduces]
  have hv := h.mul k
  rw [mul_inv_cancel₀ hne] at hv
  have he := Reduces.one.close hv
  rwa [← mul_inv_cancel₀ (h.ne hne), ← mul_sub, norm_mul, h.norm_eq hne, one_mul] at he

protected lemma div (h : Reduces x a) (k : Reduces y b) (hne : b ≠ 0) :
    Reduces (x/y) (a/b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul (k.inv hne)

protected lemma sum {ι : Type*} {f : ι → QL p} {g : ι → ZMod p} {s : Finset ι}
    (h : ∀ i ∈ s, Reduces (f i) (g i)) : Reduces (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Reduces

def unink (x : QL p) : ℤ_[p] := Function.invFun (ink p) x

lemma unink_ink (u : ℤ_[p]) : unink (ink p u) = u :=
  Function.leftInverse_invFun (ink_injective p) _

lemma isInk_ink (u : ℤ_[p]) : IsInk (ink p u) := ⟨u, rfl⟩

lemma isInk_iff_mem : IsInk x ↔ x ∈ (⊥ : Subalgebra ℤ_[p] (QL p)) := by rfl

namespace IsInk

lemma eq (h : IsInk x) : ink p (unink x) = x := by
  rcases h with ⟨a, rfl⟩
  rw [unink_ink]

protected lemma add (h : IsInk x) (k : IsInk y) : IsInk (x + y) := (ink p).range.add_mem h k
protected lemma mul (h : IsInk x) (k : IsInk y) : IsInk (x * y) := (ink p).range.mul_mem h k
protected lemma neg (h : IsInk x) : IsInk (-x) := (ink p).range.neg_mem h
protected lemma sub (h : IsInk x) (k : IsInk y) : IsInk (x - y) := (ink p).range.sub_mem h k
protected lemma zero : IsInk (0 : QL p) := (ink p).range.zero_mem
protected lemma one : IsInk (1 : QL p) := (ink p).range.one_mem

end IsInk

def MatRed (X : Mat (QL p)) (A : Mat (ZMod p)) : Prop :=
  ∀ i j, Reduces (X i j) (A i j)

namespace MatRed

variable {X Y : Mat (QL p)} {A B : Mat (ZMod p)}

lemma ink_map (m : Mat ℤ_[p]) :
    MatRed ((ink p).mapMatrix m) (PadicInt.toZMod.mapMatrix m) := fun _ _ => ink_reduces _

lemma unique (h : MatRed X A) (k : MatRed X B) : A = B :=
  Matrix.ext fun _ _ => (h ..).unique (k ..)

protected lemma zero : MatRed (0 : Mat (QL p)) 0 := fun _ _ => .zero
protected lemma one : MatRed (1 : Mat (QL p)) 1 := by simpa only [map_one] using ink_map (1 : Mat ℤ_[p])

protected lemma add (h : MatRed X A) (k : MatRed Y B) : MatRed (X + Y) (A + B) :=
  fun _ _ => (h ..).add (k ..)

protected lemma sub (h : MatRed X A) (k : MatRed Y B) : MatRed (X - Y) (A - B) :=
  fun _ _ => (h ..).sub (k ..)

protected lemma neg (h : MatRed X A) : MatRed (-X) (-A) := fun _ _ => (h ..).neg

protected lemma mul (h : MatRed X A) (k : MatRed Y B) : MatRed (X * Y) (A * B) := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact .sum fun _ _ => (h ..).mul (k ..)

protected lemma smul (hx : Reduces x a) (h : MatRed X A) : MatRed (x • X) (a • A) :=
  fun _ _ => hx.mul (h ..)

lemma trace (h : MatRed X A) : Reduces X.trace A.trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
  exact (h ..).add (h ..)

lemma det (h : MatRed X A) : Reduces X.det A.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  exact ((h ..).mul (h ..)).sub ((h ..).mul (h ..))

end MatRed

end OAI.NumberTheory.RankCircuits.XL.Gal
