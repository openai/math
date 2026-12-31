module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.FieldTheory.PerfectClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Reverse
import OAI.Algebra.Langlands.Resultant.Clear

/-!
# Perfect affine-line intervals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open Algebra.Langlands

open CategoryTheory

/--
A ring on which to draw paths connecting points. Evaluation obeys
P¹-constancy for any pair of functions glued on k-points.
-/
structure Interval {k : Type} [CommRing k] (K : Type) [Field K] [Algebra k K] where
  A : CommAlgCat.{0} k
  ofK : CommAlgCat.of k K ⟶ A
  t : A
  atK (x : K) : A ⟶ CommAlgCat.of k K
  base (x) : ofK ≫ atK x = 𝟙 _
  value (x) : (atK x) t = x
  rigid (u v : A) : (∀ x, x ≠ 0 → (atK x) u = (atK (x⁻¹)) v) →
    (atK 0) u = (atK 0) v

variable {k K : Type} [CommRing k] [Field K]

open Polynomial

private lemma polynomial_rigid [Infinite K] (u v : K[X])
    (h : ∀ x : K, x ≠ 0 → u.eval x = v.eval x⁻¹) :
    u.eval 0 = v.eval 0 := by
  have e : X ^ v.natDegree * u = v.reverse := by
    refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : K)).infinite_compl.mono ?_)
    intro x (hx : x ≠ 0)
    let := invertibleOfNonzero hx
    simp only [Set.mem_ofPred, eval_mul, eval_pow, eval_X, h x hx]
    have he := eval₂_reverse_mul_pow (RingHom.id K) x⁻¹ v
    rw [invOf_eq_inv, inv_inv, inv_pow, ← eval, ← eval] at he
    rw [← he, mul_comm (v.reverse.eval _), ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hx), one_mul]
  rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero,
    ← coeff_X_pow_mul u v.natDegree, e, zero_add, coeff_reverse, revAt_le le_rfl, Nat.sub_self]

variable [Algebra k K]
variable (k K)

theorem exists_interval_rich (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] [Infinite K] :
    ∃ I : Interval (k := k) K, PerfectRing I.A p ∧
      (IsAlgClosed K → ∀ u : I.A, (∀ x, I.atK x u = 0 ↔ I.atK 0 u = 0) →
        I.atK 0 u = I.atK 1 u) := by
  let R := PerfectClosure K[X] p
  let c := PerfectClosure.of K[X] p
  let ofK := c.comp C
  let : Algebra k R := (ofK.comp (algebraMap k K)).toAlgebra
  let ev (x : K) := PerfectClosure.lift K[X] p K (evalRingHom x)
  have eq x f : ev x (c f) = Polynomial.eval x f := rfl
  have of_eq x a : ev x (ofK a) = a := (eq x (C a)).trans (eval_C)
  let ofA : K →ₐ[k] R := { ofK with commutes' := fun _ => rfl }
  let atA (x : K) : R →ₐ[k] K := { ev x with commutes' := fun _ => of_eq x _ }
  refine ⟨⟨CommAlgCat.of k R, CommAlgCat.ofHom ofA, c X,
    (fun x => CommAlgCat.ofHom (atA x)), ?_, fun x => (eq x X).trans eval_X, ?_⟩,
    (inferInstance : PerfectRing R p), ?_⟩
  · intro x; ext; apply of_eq
  · change ∀ u v : R, (∀ x, x ≠ 0 → ev x u = ev x⁻¹ v) → ev 0 u = ev 0 v
    intro u v h
    obtain ⟨n, ⟨f,hf⟩, g,hg⟩ :=
      ((Resultant.pow_desc p u).and (Resultant.pow_desc p v)).exists

    apply iterateFrobenius_inj K p n
    rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow,
      ← hf, ← hg, eq, eq]
    refine polynomial_rigid _ _ fun x hx => ?_
    rw [← eq, ← eq, hf, hg, map_pow, map_pow, h x hx]
  · change IsAlgClosed K → ∀ u : R, _ → ev 0 u = ev 1 u
    intro _ u (h : ∀ x, ev x u = 0 ↔ ev 0 u = 0)
    by_cases h0 : ev 0 u = 0
    · exact h0.trans ((h 1).2 h0).symm
    obtain ⟨n, f, hf⟩ := (Resultant.pow_desc p u).exists
    have eg x : iterateFrobenius K p n (ev x u) = f.eval x := by
      rw [iterateFrobenius_def, ← map_pow, ← hf, eq]
    have d : f.degree = 0 := by
      by_contra ne
      obtain ⟨x,hx⟩ := IsAlgClosed.exists_root f ne
      exact h0 ((h x).1 (iterateFrobenius_inj K p n (by rw [eg,hx,map_zero])))
    apply iterateFrobenius_inj K p n
    rw [eg,eg,eq_C_of_degree_le_zero d.le,eval_C,eval_C]

theorem exists_interval (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] [Infinite K] :
    ∃ I : Interval (k := k) K, PerfectRing I.A p :=
  (exists_interval_rich k K p).imp fun _ => And.left

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
