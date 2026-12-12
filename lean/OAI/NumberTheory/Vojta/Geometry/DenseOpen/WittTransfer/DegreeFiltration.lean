module

public import OAI.NumberTheory.ABC.Witt.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Algebra.Operations
import OAI.NumberTheory.Vojta.Geometry.WittDifferential

@[expose] public section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer

structure Charge (R : Type*) [CommRing R] where
  ok : ℕ → R → Prop
  mono' {m n x} : ok m x → m ≤ n → ok n x
  add' {m x y} : ok m x → ok m y → ok m (x + y)
  zero' {m} : ok m 0
  neg' {m x} : ok m x → ok m (-x)
  one' : ok 0 1
  mul' {m n x y} : ok m x → ok n y → ok (m+n) (x * y)

namespace Charge
noncomputable section

variable {R : Type*} [CommRing R] {c : Charge R} {m n : ℕ} {x y : R}

lemma ok.mono (hx : c.ok m x) (hmn : m ≤ n) : c.ok n x := c.mono' hx hmn
lemma ok.add (hx : c.ok n x) (hy : c.ok n y) : c.ok n (x + y) := c.add' hx hy
lemma ok.neg (hx : c.ok n x) : c.ok n (-x) := c.neg' hx

lemma ok.sub (hx : c.ok n x) (hy : c.ok n y) : c.ok n (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma ok.mul (hx : c.ok m x) (hy : c.ok n y) : c.ok (m+n) (x * y) := c.mul' hx hy

lemma zero (c : Charge R) : c.ok n 0 := c.zero'
lemma one (c : Charge R) : c.ok 0 1 := c.one'

lemma ok.pow (hx : c.ok m x) (n : ℕ) : c.ok (m*n) (x^n) := by
  induction n with
  | zero => simpa using c.one
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul hx

lemma sum {ι : Type*} {s : Finset ι} {f : ι → R}
    (h : ∀ i ∈ s, c.ok n (f i)) : c.ok n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact c.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add <| ih fun i hi => h i (Finset.mem_insert_of_mem hi)

lemma prod {ι : Type*} {s : Finset ι} {f : ι → R} {d : ι → ℕ}
    (h : ∀ i ∈ s, c.ok (d i) (f i)) : c.ok (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact c.one
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self ..)).mul <| ih fun i hi => h i (Finset.mem_insert_of_mem hi)

/-- Filtration by powers of a submodule containing one. -/
def powers {k : Type*} [CommRing k] [Algebra k R]
    (M : Submodule k R) (h : 1 ∈ M) : Charge R where
  ok d z := z ∈ M ^ d
  mono' {m n z} hz hmn := (pow_le_pow_right' (Submodule.one_le.mpr h) hmn) hz
  zero' := zero_mem _
  add' := add_mem
  neg' := neg_mem
  one' := by rw [pow_zero]; exact Submodule.one_le.mp le_rfl
  mul' hx hy := by rw [pow_add]; exact Submodule.mul_mem_mul hx hy

section

open MvPolynomial

/-- Coefficientwise. -/
def mv (c : Charge R) (σ : Type*) : Charge (MvPolynomial σ R) where
  ok d f := ∀ e, c.ok d (f.coeff e)
  mono' hx h e := (hx e).mono h
  add' hx hy e := by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact (hx e).add (hy e)
  zero' e := by rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact c.zero
  neg' hx e := by rw [coeff_neg]; exact (hx e).neg

  one' e := by
    classical
    rw [coeff_one]
    split
    · exact c.one
    · exact c.zero
  mul' hx hy e := by
    classical
    rw [coeff_mul]
    exact sum fun p _ => (hx _).mul (hy _)

lemma ok.mv_C (hx : c.ok n x) {σ : Type*} : (c.mv σ).ok n (C x) := by
  classical
  intro e
  rw [coeff_C]
  split
  · exact hx
  · exact c.zero

lemma mv_X (c : Charge R) {σ : Type*} (i : σ) : (c.mv σ).ok 0 (X i) := by
  classical
  intro e
  rw [coeff_X]
  split
  · exact c.one
  · exact c.zero

lemma eval₂ {σ S : Type*} [CommSemiring S] {f : MvPolynomial σ S} {g : S →+* R} {x : σ → R}
    {d : (σ →₀ ℕ) → ℕ} {w : σ → ℕ}
    (hc : ∀ e ∈ f.support, c.ok (d e) (g (f.coeff e))) (hx : ∀ i, c.ok (w i) (x i))
    (bound : ∀ e ∈ f.support, d e + ∑ i ∈ e.support, w i * e i ≤ n) :
    c.ok n (f.eval₂ g x) := by
  rw [eval₂_eq]
  refine sum fun e he => ok.mono ((hc e he).mul ?_) (bound e he)
  exact prod fun i _ => (hx i).pow (e i)

end

section

open Polynomial

/-- Grant extra budget proportional to degree. -/
def poly (c : Charge R) (a : ℕ) : Charge R[X] where
  ok d f := ∀ i, c.ok (d+a*i) (f.coeff i)
  mono' hx h i := (hx i).mono (by omega)
  add' hx hy i := by rw [coeff_add]; exact (hx i).add (hy i)
  zero' i := by rw [coeff_zero]; exact c.zero
  neg' hx i := by rw [coeff_neg]; exact (hx i).neg
  one' i := by
    rw [coeff_one]
    split
    · exact c.one.mono (Nat.zero_le _)
    · exact c.zero
  mul' hx hy i := by
    rw [coeff_mul]
    refine sum fun p hp => ((hx _).mul (hy _)).mono ?_
    rw [← Finset.mem_antidiagonal.mp hp, Nat.mul_add]
    omega

lemma poly_monomial (c : Charge R) {a i : ℕ} (hx : c.ok (n+a*i) x) :
    (c.poly a).ok n (monomial i x) := by
  intro j
  rw [coeff_monomial]
  split
  · subst j; exact hx
  · exact c.zero

lemma ok.poly_C (hx : c.ok n x) {a : ℕ} : (c.poly a).ok n (C x) := by
  rw [← monomial_zero_left]
  exact poly_monomial _ (hx.mono (by omega))

end

/-! ### Witt filtration -/

section

open OAI.NumberTheory.ABC.Witt Polynomial

/-- Cost-zero subring. -/
def free (c : Charge R) : Subring R where
  carrier := {x | c.ok 0 x}
  zero_mem' := c.zero
  one_mem' := c.one
  add_mem' := c.add'
  neg_mem' := c.neg'
  mul_mem' := c.mul'

variable {p s : ℕ} [Fact p.Prime]

private lemma w_rule (v : W p s R) :
    (∀ i : Fin s, c.ok (m * p^i.val) (v.slot i)) ↔
    W.teich (monomial m 1) * W.map C v ∈ (W.map (c.poly 1).free.subtype).range := by
  rw [WittDifferential.witt_mem]
  refine forall_congr' fun i => ?_
  rw [W.slot_teich_mul, W.slot_map, monomial_pow, one_pow, monomial_mul_C, one_mul]
  constructor
  · intro h
    exact c.poly_monomial (by simpa using h)
  · intro h
    simpa using h (m * p^i.val)

/-- Slot `i` may spend `d * p^i`. -/
def w (c : Charge R) (p s : ℕ) [Fact p.Prime] : Charge (W p s R) where
  ok d v := ∀ i : Fin s, c.ok (d*p^i.val) (v.slot i)
  mono' h hle i := (h i).mono (Nat.mul_le_mul_right _ hle)
  zero' i := by rw [W.slot_zero]; exact c.zero
  one' := by
    rw [w_rule, monomial_zero_left, map_one, map_one, map_one, one_mul]
    exact one_mem _
  add' hx hy := by
    rw [w_rule] at hx hy ⊢
    rw [map_add, mul_add]
    exact add_mem hx hy
  neg' hx := by
    rw [w_rule] at hx ⊢
    rw [map_neg, mul_neg]
    exact neg_mem hx
  mul' {m n x y} hx hy := by
    have h : monomial (m+n) (1 : R) = monomial m 1 * monomial n 1 := by
      rw [monomial_mul_monomial, one_mul]
    rw [w_rule] at hx hy ⊢
    rw [h, map_mul, map_mul, mul_mul_mul_comm]
    exact mul_mem hx hy

lemma ok.teich (hx : c.ok n x) : (c.w p s).ok n (W.teich x) := by
  intro i
  rw [W.slot_teich]
  split
  · next h => rw [h, pow_zero, Nat.mul_one]; exact hx
  · exact c.zero

end

end
end Charge
end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
