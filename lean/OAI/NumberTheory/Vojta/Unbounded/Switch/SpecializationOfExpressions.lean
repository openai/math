module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.DominantFiber
import OAI.NumberTheory.Vojta.Unbounded.Switch.AlgebraicIndependence
import Mathlib.Algebra.Polynomial.Eval.Subring

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Polynomial Function

variable {I K : Type} [Field K] {z : Option K}

namespace Specializes

public lemma prod {y : K → I → K} {x : I → K} (s : Finset I)
    (hy : ∀ i, Specializes z (fun t => y t i) (x i)) :
    Specializes z (fun t => ∏ i ∈ s, y t i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact .const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hy i).mul ih

public lemma eval_map {R : Type} [CommRing R] {f : K → R →+* K} {f₀ : R →+* K}
    {y : K → K} {x : K} (hy : Specializes z y x)
    (hf : ∀ r, Specializes z (fun t => f t r) (f₀ r)) (p : R[X]) :
    Specializes z (fun t => (p.map (f t)).eval (y t)) ((p.map f₀).eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh =>
    simp only [Polynomial.map_add, eval_add]
    exact ih.add jh
  | monomial n a =>
    simp only [map_monomial, eval_monomial]
    exact (hf a).mul (hy.pow n)

end Specializes

def Fiber (z : Option K) (y : K → I → K) (x : I → K) : Prop :=
  ∀ i, Specializes z (fun t => y t i) (x i)

lemma Fiber.update [DecidableEq I] {y : K → I → K} {x : I → K}
    {f : K → K} {c : K} (h : Fiber z y x) (i : I) (hf : Specializes z f c) :
    Fiber z (fun t => update (y t) i (f t)) (update x i c) := by
  intro j
  by_cases e : j = i
  · simpa only [e, update_self]
  · simp only [update_of_ne e]
    exact h j

variable [CharZero K]

lemma lift_monic {x : I → K} (hx : AlgebraicIndependent ℚ x) (i : I)
    (p : K[X]) (hm : p.Monic) (hc : ∀ n, p.coeff n ∈ others x i) (y : K → I → K) :
    ∃ q : K → K[X], (∀ t, (q t).Monic ∧ (q t).natDegree = p.natDegree ∧
      ∀ n, (q t).coeff n ∈ others (y t) i) ∧
      ∀ z, Fiber z y x →
        Specializes z (fun t => (q t).eval (y t i)) (p.eval (x i)) ∧
        Specializes z (fun t => (derivative (q t)).eval (y t i)) ((derivative p).eval (x i)) := by
  -- Lift p to a monic polynomial with coefficients polynomials in the other variables.
  let J := {j // j ≠ i}
  let e (w : I → K) : MvPolynomial J ℚ →+* K :=
    (MvPolynomial.aeval (fun j : J => w j)).toRingHom
  have range (w : I → K) (a : K) : a ∈ others w i ↔ ∃ r, e w r = a := by
    rw [others, Set.image_eq_range, Algebra.adjoin_range_eq_range_aeval]
    rfl
  have hinj : Injective (e x) := hx.comp _ Subtype.val_injective
  obtain ⟨r, rfl⟩ : ∃ r, Polynomial.map (e x) r = p :=
    (mem_map_range (e x)).mpr (fun n => (range x _).mp (hc n))
  have hr : r.Monic := hinj.monic_map_iff.mpr hm
  -- Thus specialize at the family.
  refine ⟨fun t => r.map (e (y t)), fun t => ⟨hr.map _, ?_, fun n => ?_⟩, fun z hz => ?_⟩
  · rw [hr.natDegree_map, hr.natDegree_map]
  · rw [coeff_map, range]
    exact ⟨_, rfl⟩
  · have he (a) : Specializes z (fun t => e (y t) a) (e x a) :=
      .mvaeval (fun j : J => hz j) a
    simp only [derivative_map]
    exact ⟨(hz i).eval_map he _, (hz i).eval_map he _⟩

variable [DecidableEq I] {x : I → K}

lemma Move.transport {x' : I → K} {d : K} {n : ℕ} (h : Move x x' d n)
    (hx : AlgebraicIndependent ℚ x) (y : K → I → K) :
    ∃ y' e, (∀ t, Move (y t) (y' t) (e t) n) ∧
      ∀ z, Fiber z y x → Fiber z y' x' ∧ Specializes z e d := by
  cases h with
  | reflect i a =>
    exact ⟨_, _, fun _ => .reflect i a, fun _ hz =>
      ⟨hz.update i ((Specializes.const _).sub (hz i)), .const _⟩⟩
  | invert i =>
    have hi := hx.ne_zero i
    exact ⟨_, _, fun _ => .invert i, fun _ hz =>
      ⟨hz.update i ((hz i).inv hi), .div (.const _) ((hz i).pow _) (pow_ne_zero _ hi)⟩⟩
  | pair i j hij =>
    have hi := hx.ne_zero i
    exact ⟨_, _, fun _ => .pair i j hij, fun _ hz =>
      ⟨(hz.update i ((hz i).inv hi)).update j ((hz j).div (hz i) hi),
        .div (.const _) ((hz i).pow _) (pow_ne_zero _ hi)⟩⟩
  | monic i p hm hd hc =>
    obtain ⟨q, hq, hspec⟩ := lift_monic hx i p hm hc y
    refine ⟨_, _, ?_, fun z hz =>
      ⟨hz.update i (hspec z hz).1, (hspec z hz).2⟩⟩
    intro t
    obtain ⟨hq, hdeg, hc⟩ := hq t
    rw [← hdeg] at hd ⊢
    exact .monic i _ hq hd hc

/-- Vary a generated expression along a family, with all specializations back
to the original tuple yielding the original expression. -/
public theorem Generated.transport [Fintype I] {j : K} {l : Multiset ℕ} (h : Generated x j l)
    (hx : AlgebraicIndependent ℚ x) (y : K → I → K) :
    ∃ g, (∀ t, Generated (y t) (g t) l) ∧ ∀ z,
      (∀ i, Specializes z (fun t => y t i) (x i)) → Specializes z g j := by
  induction h generalizing y with
  | sep hsep =>
    obtain ⟨c, rfl⟩ := hsep
    refine ⟨_, fun t => .sep ⟨c, rfl⟩, fun z hz => ?_⟩
    exact .prod _ fun i => ((hz i).sub (.const _)).inv (sub_ne_zero.mpr (ne_rat hx i _))
  | step h _ ih =>
    obtain ⟨y', e, hm, hspec⟩ := h.transport hx y
    obtain ⟨g, hg, hspec'⟩ := ih (h.ai hx) y'
    exact ⟨_, fun t => .step (hm t) (hg t), fun z hz =>
      (hspec z hz).2.mul (hspec' z (hspec z hz).1)⟩

end OAI.NumberTheory.Vojta.Unbounded.Switch
