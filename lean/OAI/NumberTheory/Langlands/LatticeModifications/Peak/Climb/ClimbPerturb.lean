module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.CanBound
public import OAI.NumberTheory.Langlands.AG.Tangent.Polynomial
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.CanBoundUtil

/-!
# Cost of perturbing a homogeneous expression

Simultaneous bounds for two expressions of degree `k`, and bound
for their difference with an extra factor `k * e`. Multiplicative,
since degrees add.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb
open Collapse MvPolynomial

variable {ι : Type} [Finite ι]

structure Perturb (F : Set (ι → ℝ)) (e : ℝ) (j : ℕ) (x y : MvPolynomial ι ℂ)
    (a : ℝ) : Prop where
  left : Cost F j x a
  right : Cost F j y a
  error : Cost F j (x-y) (e * (j*a))

variable {F : Set (ι → ℝ)} {e : ℝ} {j k : ℕ} {x y z w : MvPolynomial ι ℂ} {a b : ℝ}

namespace Perturb

lemma mono (he : 0 ≤ e) (h : Perturb F e j x y a) (l : a ≤ b) : Perturb F e j x y b :=
  ⟨h.left.mono l,h.right.mono l,h.error.mono (by gcongr)⟩

lemma zero : Perturb F e j 0 0 0 :=
  ⟨.zero,.zero,by rw [mul_zero,mul_zero,sub_self]; exact .zero⟩

lemma one : Perturb F e 0 1 1 1 :=
  ⟨.one,.one,by rw [Nat.cast_zero,zero_mul,mul_zero,sub_self]; exact .zero⟩

lemma add (h : Perturb F e j x y a) (g : Perturb F e j z w b) :
    Perturb F e j (x+z) (y+w) (a+b) := by
  refine ⟨h.left.add g.left,h.right.add g.right,?_⟩
  rw [add_sub_add_comm, mul_add, mul_add]
  exact h.error.add g.error

lemma sum {I : Type} {s : Finset I} {X Y : I → MvPolynomial ι ℂ} {A : I → ℝ}
    (h : ∀ i ∈ s, Perturb F e j (X i) (Y i) (A i)) :
    Perturb F e j (∑ i ∈ s, X i) (∑ i ∈ s, Y i) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : Perturb F e j 0 0 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

lemma mul (h : Perturb F e j x y a) (g : Perturb F e k z w b) :
    Perturb F e (j+k) (x*z) (y*w) (a*b) := by
  refine ⟨Cost.mul h.left g.left,Cost.mul h.right g.right,?_⟩
  rw [Nat.cast_add, show x*z-y*w = (x-y)*z + y*(z-w) by ring,
    show e*((j+k : ℝ)*(a*b)) = e*(j*a)*b + a*(e*(k*b)) by ring]
  exact (Cost.mul h.error g.left).add (Cost.mul h.right g.error)

lemma prod {I : Type} {s : Finset I} {X Y : I → MvPolynomial ι ℂ} {A : I → ℝ} {r : I → ℕ}
    (h : ∀ i ∈ s, Perturb F e (r i) (X i) (Y i) (A i)) :
    Perturb F e (∑ i ∈ s, r i) (∏ i ∈ s, X i) (∏ i ∈ s, Y i) (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one : Perturb F e 0 1 1 1)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

lemma pow (h : Perturb F e 1 x y a) (n : ℕ) : Perturb F e n (x^n) (y^n) (a^n) := by
  induction n with
  | zero => simpa using (one : Perturb F e 0 1 1 1)
  | succ n ih => simpa only [pow_succ] using ih.mul h

lemma panel (he : 0 ≤ e) (h : Perturb F e 1 x y a) (g : Perturb F e 1 z w b) (r : ℕ) :
    Perturb F e r (AG.Tangent.poly r x z) (AG.Tangent.poly r y w) ((2*(a+b))^r) := by
  have ha := Cost.nonneg h.left
  have hb := Cost.nonneg g.left
  refine mono he (sum (A := fun _ => (a+b)^r) (s := Finset.range (r+1))
    (X := fun j => x^j * (x+z)^(r-j)) (Y := fun j => y^j * (y+w)^(r-j)) ?_) ?_
  · intro j hj
    have t := ((h.mono he (le_add_of_nonneg_right hb)).pow j).mul ((h.add g).pow (r-j))
    rwa [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp <| Finset.mem_range.mp hj)] at t
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow]
    gcongr
    exact_mod_cast (show r+1 ≤ 2^r from Nat.lt_two_pow_self)

end Perturb

lemma panel_zero {R : Type} [CommSemiring R] (r : ℕ) (v : R) :
    AG.Tangent.poly r 0 v = v^r := by
  simp [AG.Tangent.poly, Finset.sum_range_succ', pow_succ]


/-- Compare a power to a perturbed monic block with many panels. -/
lemma Perturb.block {I : Type} {s : Finset I}
    {r : I → ℕ} {u : I → MvPolynomial ι ℂ} {d : ℕ}
    (he : 0 ≤ e) (hd : ∑ i ∈ s, r i = d) (hb : 0 ≤ b)
    (h : Perturb F e 1 x y a) (g : ∀ i ∈ s, Perturb F e 1 0 (u i) b)
    (m : ℕ) :
    Perturb F e (m+d) (x^(m+d))
      (y^m * ∏ i ∈ s, AG.Tangent.poly (r i) (u i) y) ((2*(b+a))^(m+d)) := by
  have ha := Cost.nonneg h.left
  rw [pow_add, pow_add]
  refine ((h.mono he (show a ≤ 2*(b+a) by linarith)).pow m).mul ?_
  have t := Perturb.prod (fun i hi => (g i hi).panel he h (r i))
  simpa only [panel_zero, Finset.prod_pow_eq_pow_sum, hd] using t

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb
