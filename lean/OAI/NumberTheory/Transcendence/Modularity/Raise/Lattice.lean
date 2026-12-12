module

public import OAI.NumberTheory.Transcendence.Modularity.Raise.Ops
public import OAI.NumberTheory.Transcendence.Modularity.Residual.Basic

/-!
# Integral automorphic functions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)

namespace Raising

open JL GLq Filter
open scoped Topology

variable {p q r : Primes} {S : Finset Primes}

variable {D : Definite S}

def Whole (p : Primes) (x : D.aut) : Prop :=
  ∀ s, Integral p (B.eval s x)

def Near (p : Primes) (x y : D.aut) : Prop :=
  ∀ s, Close p (B.eval s x) (B.eval s y)

def Primitive (p : Primes) (x : D.aut) : Prop :=
  Whole p x ∧ ¬ Near p x 0

variable {x y z w : D.aut} {a b : ℂ}

namespace Near

lemma refl (x : D.aut) : Near p x x := fun _ => Close.refl _
lemma symm (h : Near p x y) : Near p y x := fun s => (h s).symm
lemma trans (h : Near p x y) (k : Near p y z) : Near p x z := fun s => (h s).trans (k s)

lemma add (h : Near p x y) (k : Near p z w) : Near p (x + z) (y + w) :=
  fun s => (h s).add (k s)

lemma neg (h : Near p x y) : Near p (-x) (-y) :=
  fun s => (h s).neg

lemma sub (h : Near p x y) (k : Near p z w) : Near p (x - z) (y - w) :=
  fun s => (h s).sub (k s)

lemma smul (h : Near p x y) (ha : Integral p a) : Near p (a • x) (a • y) :=
  fun s => (h s).mul_left ha

lemma scalar (h : Close p a b) (hx : Whole p x) : Near p (a • x) (b • x) :=
  fun s => h.mul_right (hx s)

lemma act (h : Near p x y) (g) : Near p (D.aut.ρ g x) (D.aut.ρ g y) := fun _ => h _

lemma sum {ι : Type*} {s : Finset ι} {x y : ι → D.aut} (h : ∀ i ∈ s, Near p (x i) (y i)) :
    Near p (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  intro t
  rw [map_sum, map_sum]
  exact Close.sum fun i m => h i m t

lemma whole (h : Near p x y) (k : Whole p y) : Whole p x :=
  fun s => (h s).integral (k s)

end Near

namespace Whole

lemma zero : Whole p (0 : D.aut) := fun _ => Integral.zero p

lemma add (h : Whole p x) (k : Whole p y) : Whole p (x + y) :=
  fun s => (h s).add (k s)

lemma neg (h : Whole p x) : Whole p (-x) :=
  fun s => (h s).neg

lemma sub (h : Whole p x) (k : Whole p y) : Whole p (x - y) :=
  fun s => (h s).sub (k s)

lemma smul (h : Whole p x) (ha : Integral p a) : Whole p (a • x) :=
  fun s => ha.mul (h s)

lemma sum {ι : Type*} {s : Finset ι} {x : ι → D.aut} (h : ∀ i ∈ s, Whole p (x i)) :
    Whole p (∑ i ∈ s, x i) := by
  intro t
  rw [map_sum]
  exact Integral.sum fun i m => h i m t

lemma act (h : Whole p x) (g) : Whole p (D.aut.ρ g x) := fun _ => h _

end Whole

structure Bounded (p : Primes) (F : Module.End ℂ D.aut) : Prop where
  whole {x : D.aut} : Whole p x → Whole p (F x)
  near {x y : D.aut} : Near p x y → Near p (F x) (F y)

lemma bounded_act (g) : Bounded p (D.aut.ρ g) :=
  ⟨fun h => h.act g, fun h => h.act g⟩

variable (h : q ∉ S)

lemma bounded_heck : Bounded p (heck D.aut h) := by
  have eq (x) : heck D.aut h x =
      (∑ j : Fin q, D.aut.ρ (sg h (n q j.val * GLq.a q (πq q))) x) +
        D.aut.ρ (sg h (d q (πq q))) x := by rw [heck, T_apply, U_apply]; rfl
  constructor
  · intro x hx
    rw [eq]
    exact (Whole.sum (fun _ _ => hx.act _)).add (hx.act _)
  · intro x y hx
    rw [eq, eq]
    exact (Near.sum (fun _ _ => hx.act _)).add (hx.act _)

lemma bounded_gap : Bounded p (gap D.aut h) := by
  have i := ((Integral.natCast p q).add (Integral.one p)).pow 2
  constructor
  · intro x hx
    rw [gap_apply]
    exact ((bounded_heck h).whole ((bounded_heck h).whole hx)).sub
      ((show Whole _ (cent D.aut h x) from hx.act _).smul i)
  · intro x y hx
    rw [gap_apply, gap_apply]
    exact ((bounded_heck h).near ((bounded_heck h).near hx)).sub
      ((show Near _ (cent D.aut h x) (cent D.aut h y) from hx.act _).smul i)

lemma primitive [Definite.Theory] (p : Primes) (nx : x ≠ 0) : ∃ c : ℂ, Primitive p (c • x) := by
  obtain ⟨J, co, hJ⟩ := Subgroup.exists_co (B.action_invariant x)
  have hx : x ∈ D.aut.Fixed J := D.aut.mem_Fixed.mpr fun _ hg => hJ hg
  let f := B.fixedEquiv co.isOpen ⟨x, hx⟩
  have := D.lattice.finite_orb co.isOpen
  have : Nonempty (Orb (Space D) J) := ⟨Orb.mk J (JL.Z.mk _ 1)⟩
  obtain ⟨i, m⟩ := Finite.exists_max (fun i => pnorm p (f i))
  obtain ⟨t, rfl⟩ := Orb.mk_surjective i
  have le s : pnorm p (B.eval s x) ≤ pnorm p (B.eval t x) := m (Orb.mk J s)
  obtain ⟨s, n⟩ : ∃ s, B.eval s x ≠ 0 := by by_contra! e; exact nx (B.ext e)
  have pos := ((pnorm p).pos n).trans_le (le s)
  have nt : B.eval t x ≠ 0 := fun e => pos.ne' (by rw [e, map_zero])
  refine ⟨(B.eval t x)⁻¹, fun s => ?_, fun bad => ?_⟩
  · rw [map_smul, smul_eq_mul, Integral, map_mul]
    exact show pnorm p ((B.eval t x)⁻¹) * _ ≤ 1 from by
      rw [map_inv₀]
      exact (inv_mul_le_one₀ pos).mpr (le s)
  · have b := (bad t).lt
    rw [map_smul, map_zero, sub_zero, smul_eq_mul, inv_mul_cancel₀ nt, map_one] at b
    exact (lt_irrefl _ b)

lemma round (p : Primes) (x : D.aut) :
    ∃ z, Near p z x ∧ ∀ g g', Near p (D.aut.ρ g x) (D.aut.ρ g' x) →
      D.aut.ρ g z = D.aut.ρ g' z := by
  let r : Setoid ℂ := ⟨Close p, Close.equivalence⟩
  let f := fun s => (Quotient.mk r (B.eval s x)).out
  let z : D.aut :=
    ⟨f, (B.smooth x).mono fun _ h s => congrArg (fun b => (Quotient.mk r b).out) (h s)⟩
  refine ⟨z, fun s => Quotient.exact (s := r) (Quotient.out_eq _), fun g g' h => B.ext fun s => ?_⟩
  exact congrArg Quotient.out (Quotient.sound (s := r) (h s))

/-- Separation by annihilators. Given a spanning family of simultaneous
eigenvectors and an approximate eigenvector in its span (or near the span),
find an actual eigenvector from the family with all the right residues.

No integrality needed on family or coefficients; in fact we do not
need the operators to commute globally.
-/
theorem separate {T ι : Type*}
    (op : T → Module.End ℂ D.aut) (target : T → ℂ)
    (bo : ∀ t, Bounded p (op t)) (it : ∀ t, Integral p (target t))
    (nx : ¬Near p x 0) (approx : ∀ t, Near p (op t x) (target t • x))
    (terms : ι → D.aut) (eig : ∀ t i, ∃ z : ℂ, op t (terms i) = z • terms i)
    (s : Finset ι) (c : ι → ℂ)
    (span : Near p (∑ i ∈ s, c i • terms i) x) :
    ∃ i, terms i ≠ 0 ∧ ∀ t (z : ℂ), op t (terms i) = z • terms i → Close p z (target t) := by
  classical
  by_contra! bad
  induction s using Finset.induction generalizing c with
  | empty =>
    rw [Finset.sum_empty] at span
    exact nx span.symm
  | insert i s hi ih =>
    by_cases nz : terms i = 0
    · rw [Finset.sum_insert hi, nz, smul_zero, zero_add] at span
      exact ih c span
    obtain ⟨t, z, hz, n⟩ := bad i nz
    let d := z - target t
    have le : 1 ≤ pnorm p d := not_lt.mp n
    have nd : d ≠ 0 := fun e => (not_le.mpr zero_lt_one) (by rwa [e, map_zero] at le)
    have id : Integral p (d⁻¹) := by
      rw [Integral, map_inv₀]
      exact inv_le_one_of_one_le₀ le
    let F := LinearMap.id - d⁻¹ • (op t - target t • LinearMap.id)
    have near y (hy : Near p y x) : Near p (F y) x := by
      have small := ((((bo t).near hy).trans (approx t)).sub (hy.smul (it t))).smul id
      rw [sub_self, smul_zero] at small
      exact (hy.sub small).trans (by rw [sub_zero]; exact .refl x)
    have del : F (terms i) = 0 := by
      change terms i - d⁻¹ • (op t (terms i) - target t • terms i) = _
      rw [hz, ← sub_smul, ← mul_smul, inv_mul_cancel₀ nd, one_smul, sub_self]
    have m := near _ span
    rw [Finset.sum_insert hi, map_add, map_smul, del, smul_zero, zero_add, map_sum] at m
    choose a eq using eig t
    refine ih (fun j => c j * (1 - d⁻¹ * (a j - target t))) ?_
    convert m using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, mul_smul, sub_smul, one_smul, mul_smul, sub_smul, ← eq]
    rfl

end Raising
end OAI.NumberTheory.Transcendence.Modularity
