module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Dynamics.Newton

/-!
Simple equations over transcendence coordinates, and lifting them
uniquely across nilpotents.
-/

public section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
variable {I : Type*}

namespace Simple

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

open MvPolynomial


lemma eval₂_elim (c : R →+* S) (t : I → S) (y : S) (P : MvPolynomial (Option I) R) :
    eval₂Hom c (Option.elim' y t) P =
      Polynomial.eval₂ (eval₂Hom c t) y (optionEquivLeft _ _ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, Polynomial.eval₂_add]
  | mul_X _ i h =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, h]
    cases i <;> simp

lemma equiv_pderiv_none (P : MvPolynomial (Option I) R) :
    optionEquivLeft _ _ (pderiv none P) = Polynomial.derivative (optionEquivLeft _ _ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X _ i h =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, Polynomial.derivative_mul, h]
    cases i <;> simp


lemma map_elim (φ : S →+* T) (c : R →+* S) (t : I → S) (y : S)
    (P : MvPolynomial (Option I) R) :
    φ (eval₂Hom c (Option.elim' y t) P) =
      eval₂Hom (φ.comp c) (Option.elim' (φ y) (φ ∘ t)) P := by
  rw [map_eval₂Hom, show (fun i => φ (Option.elim' y t i)) =
    Option.elim' (φ y) (φ ∘ t) by funext i; cases i <;> rfl]

lemma newton (c : R →+* S) (t : I → S) (P : MvPolynomial (Option I) R)
    (y : S) (hne : IsNilpotent (eval₂Hom c (Option.elim' y t) P))
    (hunit : IsUnit (eval₂Hom c (Option.elim' y t) (pderiv none P))) :
    ∃! y', IsNilpotent (y - y') ∧ eval₂Hom c (Option.elim' y' t) P = 0 := by
  simp only [eval₂_elim, equiv_pderiv_none] at hne hunit ⊢
  let := (eval₂Hom c t).toAlgebra
  exact Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero (P := optionEquivLeft _ _ P)
    (x := y) hne hunit


lemma lift_unique (φ : S →+* T) (surj : Function.Surjective φ)
    (nil : ∀ x, φ x = 0 → IsNilpotent x)
    (c : R →+* S) (t : I → S) (P : MvPolynomial (Option I) R)
    (y : T)
    (hy : eval₂Hom (φ.comp c) (Option.elim' y (φ ∘ t)) P = 0)
    (hunit : IsUnit (eval₂Hom (φ.comp c) (Option.elim' y (φ ∘ t)) (pderiv none P))) :
    ∃! y', φ y' = y ∧ eval₂Hom c (Option.elim' y' t) P = 0 := by
  have lift (x : S) (h : IsUnit (φ x)) : IsUnit x := by
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨z, rfl⟩ := surj b
    have := (nil (x*z-1) (by simp [hb])).isUnit_add_one
    rw [sub_add_cancel] at this
    exact isUnit_of_mul_isUnit_left this
  obtain ⟨a, rfl⟩ := surj y
  obtain ⟨b, ⟨hn, he⟩, hu⟩ := newton c t P a
    (nil _ (by rw [map_elim, hy]))
    (lift _ (by rw [map_elim]; exact hunit))
  refine ⟨b, ⟨?_, he⟩, fun z ⟨hz, ez⟩ => hu z ⟨nil _ (by rw [map_sub, hz, sub_self]), ez⟩⟩
  exact (newton _ _ _ _ (by rw [hy]; exact IsNilpotent.zero) hunit).unique
    ⟨by rw [← map_sub]; exact hn.map φ, by rw [←map_elim, he, map_zero]⟩
    ⟨by rw [sub_self]; exact IsNilpotent.zero, hy⟩


end Simple

open Polynomial in
private lemma univariate {R F : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing F] [Algebra R F] (inj : Function.Injective (algebraMap R F))
    (y : F) (hy : IsAlgebraic R y) :
    ∃ P : Polynomial R, aeval y P = 0 ∧ aeval y (derivative P) ≠ 0 := by
  let s : Set (Polynomial R) := {p | p ≠ 0 ∧ aeval y p = 0}
  let H : WellFounded (fun a b : Polynomial R => a.degree < b.degree) :=
    InvImage.wf degree wellFounded_lt
  let P := H.min s hy
  obtain ⟨(hne : P ≠ 0), (he : aeval y P = 0)⟩ := H.min_mem s hy
  refine ⟨P, he, fun h => H.not_lt_min s (x := derivative P) ⟨?_, h⟩
    (degree_derivative_lt hne)⟩
  intro hzero
  apply hne
  rw [eq_C_of_derivative_eq_zero hzero] at he ⊢
  rw [aeval_C, ← map_zero (algebraMap R F)] at he
  rw [inj he, map_zero]


open MvPolynomial

/-- Over a field of characteristic zero, simple equation in an additional
variable, at any specified value of that variable. -/
lemma simple_equation {k F : Type*} [Field k] [Field F] [Algebra k F] [CharZero F]
    {t : I → F} (ht : IsTranscendenceBasis k t) (y : F) :
    ∃ P : MvPolynomial (Option I) k, aeval (Option.elim' y t) P = 0 ∧
      aeval (Option.elim' y t) (pderiv none P) ≠ 0 := by
  obtain ⟨q, hq⟩ := univariate (R := ↥(Algebra.adjoin k (Set.range t))) Subtype.val_injective
    y (ht.isAlgebraic.1 y)
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective ht.1.aevalEquiv.toAlgHom.toRingHom
    ht.1.aevalEquiv.surjective q
  obtain ⟨P, rfl⟩ := (optionEquivLeft k I).surjective q
  simp only [Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval₂_map] at hq
  refine ⟨P, ?_⟩
  change eval₂Hom (algebraMap k F) _ P = 0 ∧ eval₂Hom (algebraMap k F) _ _ ≠ 0
  rw [Simple.eval₂_elim, Simple.eval₂_elim, Simple.equiv_pderiv_none]
  exact hq

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
