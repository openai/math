module

public import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! # Horizontal finite covers of affine space allow through-lifting -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open MvPolynomial Function

private lemma lower {R B : Type} [CommRing R] [CommRing B] [IsIntegrallyClosed R]
    [IsDomain B] (g : R →+* B) (hg : g.Finite) (inj : Injective g)
    (q : Ideal B) [q.IsPrime] (p : Ideal R) [p.IsPrime] (le : p ≤ q.comap g) :
    ∃ u ≤ q, u.IsPrime ∧ u.comap g = p := by
  let := g.toAlgebra
  have : Module.Finite R B := hg
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).mpr inj
  change p ≤ q.under R at le
  rcases le.lt_or_eq with lt|eq
  · obtain ⟨u,m,i,e⟩ := Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt q lt
    exact ⟨u,m,i,e.1.symm⟩
  · exact ⟨q,le_rfl,inferInstance,eq.symm⟩

variable {R B A K : Type} [CommRing R] [CommRing B] [CommRing A] [CommRing K]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
private lemma fin_map (g : R →+* B) (fin : g.Finite) (σ : Type) :
    (MvPolynomial.map (σ := σ) g).Finite := by
  let := g.toAlgebra
  have : Module.Finite R B := fin
  change Module.Finite (MvPolynomial σ R) (MvPolynomial σ B)
  exact .equiv (Algebra.IsPushout.equiv R (MvPolynomial σ R) B (MvPolynomial σ B)).toLinearEquiv

variable [IsDomain R] [UniqueFactorizationMonoid R] [IsDomain A] [IsDomain K]

private lemma through_domain [IsDomain B]
    (g : R →+* B) (f : R →+* A) (x : B →+* K) (y : A →+* K)
    (sq : ∀ a, x (g a) = y (f a)) (fin : g.Finite) (inj : Injective g) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D)
      (i : A →+* D) (j : B →+* D) (z : D →+* K),
      i.Finite ∧ Injective i ∧
      (∀ a, z (i a) = y a) ∧ (∀ b, z (j b) = x b) ∧ (∀ a, j (g a) = i (f a)) := by
  let q : MvPolynomial A R →+* A := eval₂Hom f id
  let w : MvPolynomial A B →+* K := eval₂Hom x y
  have sur : Surjective q := fun a => ⟨X a,by simp [q]⟩
  have over : w.comp (map g) = y.comp q := by
    ext
    · simp [w,q,sq]
    · simp [w,q]
  have := RingHom.ker_isPrime q
  have := RingHom.ker_isPrime w
  obtain ⟨u,l,prime,e⟩ := lower (map g) (fin_map g fin A) (map_injective g inj)
    (RingHom.ker w) (RingHom.ker q) (by
      intro a ha
      change (w.comp (map g)) a = 0
      rw [over,RingHom.comp_apply,show q a = 0 from ha,map_zero])
  let π := Ideal.Quotient.mk u
  let h := π.comp (map g)
  have he : RingHom.ker h = RingHom.ker q := by
    rw [←e]; ext a; exact Ideal.Quotient.eq_zero_iff_mem
  let i := q.liftOfSurjective sur ⟨h,he.ge⟩
  have eq (a) : i (q a) = π (map g a) := RingHom.liftOfSurjective_comp_apply _ _ ⟨h,he.ge⟩ a
  let z := Ideal.Quotient.lift u w l
  refine ⟨_,_,inferInstance,i,π.comp C,z,?_,?_,?_,?_,?_⟩
  · apply RingHom.Finite.of_comp_finite (f := q)
    have : i.comp q = h := RingHom.ext eq
    rw [this]
    exact (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp (fin_map g fin _)
  · apply (injective_iff_map_eq_zero i).mpr
    rintro a ha
    obtain ⟨a,rfl⟩ := sur a
    rw [eq] at ha
    exact he.le (show a ∈ RingHom.ker h from ha)
  · intro a; obtain ⟨a,rfl⟩ := sur a
    rw [eq]
    exact DFunLike.congr_fun over a
  · exact fun b => eval₂Hom_C ..
  · intro a
    simpa [q] using (eq (C a)).symm

lemma spray_through
    (g : R →+* B) (f : R →+* A) (x : B →+* K) (y : A →+* K)
    (sq : ∀ a, x (g a) = y (f a)) (fin : g.Finite)
    (reg : ∀ {a}, a ≠ 0 → ∀ c, g a * c = 0 → c = 0) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D)
      (i : A →+* D) (j : B →+* D) (z : D →+* K),
      i.Finite ∧ Injective i ∧
      (∀ a, z (i a) = y a) ∧ (∀ b, z (j b) = x b) ∧ (∀ a, j (g a) = i (f a)) := by
  have := RingHom.ker_isPrime x
  obtain ⟨p,h,l⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := RingHom.ker x))
  have := h.1.1
  obtain ⟨D,_,_,i,j,z,fin',inj',eqi,eqj,e⟩ :=
    through_domain ((Ideal.Quotient.mk p).comp g) f (Ideal.Quotient.lift p x l) y sq
      ((RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp fin)
      ((injective_iff_map_eq_zero _).mpr (by
        intro a ha
        by_contra hn
        have m : g a ∈ nonZeroDivisors B := mem_nonZeroDivisors_iff_left.mpr (reg hn)
        exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes h)
          (Ideal.Quotient.eq_zero_iff_mem.mp ha) m))
  exact ⟨D,_,inferInstance,i,j.comp (Ideal.Quotient.mk p),z,fin',inj',eqi,
    fun b => eqj (Ideal.Quotient.mk p b),e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
