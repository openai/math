module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient

public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Rational functions over local rings

`Gauss σ R` denotes the local ring R(t), for any variable set σ.
This construction is functorial in R for *all* maps of local rings,
even non-local homomorphisms. Used in the projectivity argument.

Over factorial local rings we also develop the theory of
reduced fraction presentations (essentially homogeneous coordinates).
-/

@[expose] public section

noncomputable section

open MvPolynomial IsLocalRing

namespace OAI.NumberTheory.Transcendence.AGp.Coverage

def Gauss.ideal (σ : Type) (R : Type) [CommRing R] [IsLocalRing R] :
    Ideal (MvPolynomial σ R) :=
  RingHom.ker (MvPolynomial.map (residue R))

instance (σ : Type) (R : Type) [CommRing R] [IsLocalRing R] :
    (Gauss.ideal σ R).IsPrime := RingHom.ker_isPrime _

def Gauss (σ : Type) (R : Type) [CommRing R] [IsLocalRing R] : Type :=
  Localization.AtPrime (Gauss.ideal σ R)

namespace Gauss

variable (σ R : Type) [CommRing R] [IsLocalRing R]

instance : CommRing (Gauss σ R) := inferInstanceAs (CommRing (Localization.AtPrime _))

instance : Algebra (MvPolynomial σ R) (Gauss σ R) :=
  inferInstanceAs (Algebra _ (Localization.AtPrime _))

instance : IsLocalization.AtPrime (Gauss σ R) (ideal σ R) :=
  inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime _) _)

instance : IsLocalRing (Gauss σ R) :=
  IsLocalization.AtPrime.isLocalRing _ (ideal σ R)

def const : R →+* Gauss σ R := (algebraMap (MvPolynomial σ R) _).comp C

variable {σ R} {S T : Type} [CommRing S] [IsLocalRing S] [CommRing T] [IsLocalRing T]

abbrev poly : MvPolynomial σ R →+* Gauss σ R := algebraMap _ _

lemma primitive_iff {p : MvPolynomial σ R} :
    p ∈ (ideal σ R).primeCompl ↔ ∃ i, IsUnit (coeff i p) := by
  change (MvPolynomial.map (residue R) p ≠ 0) ↔ _
  simp only [Ne, MvPolynomial.ext_iff, not_forall]
  exact exists_congr fun i => by
    change coeff i (MvPolynomial.map (residue R) p) ≠ coeff i 0 ↔ IsUnit (coeff i p)
    rw [coeff_map_apply, coeff_zero_apply]
    exact residue_ne_zero_iff_isUnit _

lemma unit_poly (p : MvPolynomial σ R) :
    IsUnit (poly p) ↔ ∃ i, IsUnit (coeff i p) :=
  (IsLocalization.AtPrime.isUnit_to_map_iff _ (ideal σ R) p).trans primitive_iff

instance : IsLocalHom (const σ R) where
  map_nonunit a ha := by
    change IsUnit (poly (C a : MvPolynomial σ R)) at ha
    classical
    simpa [unit_poly, coeff_C, apply_ite IsUnit] using ha

lemma const_injective : Function.Injective (const σ R) := by
  intro a b h
  change algebraMap (MvPolynomial σ R) (Gauss σ R) (C a) = poly (C b) at h
  obtain ⟨⟨p, hp⟩, e⟩ := IsLocalization.exists_of_eq (M := (ideal σ R).primeCompl) h
  obtain ⟨i, hi⟩ := primitive_iff.mp hp
  apply hi.mul_left_inj.mp
  change p * C a = p * C b at e
  rw [mul_comm p, mul_comm p] at e
  simpa using congrArg (coeff i) e

variable (σ) in
def map (φ : R →+* S) : Gauss σ R →+* Gauss σ S :=
  IsLocalization.map _ (MvPolynomial.map φ) (M := (ideal σ R).primeCompl)
    (T := (ideal σ S).primeCompl) (by
      intro p hp
      obtain ⟨i, hi⟩ := primitive_iff.mp hp
      change MvPolynomial.map φ p ∈ (ideal σ S).primeCompl
      exact primitive_iff.mpr ⟨i, by rw [coeff_map_apply]; exact hi.map _⟩)

lemma map_poly (φ : R →+* S) (p : MvPolynomial σ R) :
    map σ φ (poly p) = poly (MvPolynomial.map φ p) :=
  IsLocalization.map_eq _ _

lemma map_const (φ : R →+* S) (a : R) : map σ φ (const σ R a) = const σ S (φ a) := by
  change map σ φ (poly (C a)) = _
  rw [map_poly, map_C]
  rfl

lemma map_comp (ψ : S →+* T) (φ : R →+* S) :
    map σ (ψ.comp φ) = (map σ ψ).comp (map σ φ) := by
  apply IsLocalization.ringHom_ext (ideal σ R).primeCompl
  refine RingHom.ext fun p => ?_
  change map σ (ψ.comp φ) (poly p) = map σ ψ (map σ φ (poly p))
  rw [map_poly, map_poly, map_poly, MvPolynomial.map_map]

lemma poly_injective [IsDomain R] :
    Function.Injective (poly : MvPolynomial σ R →+* Gauss σ R) :=
  IsLocalization.injective _ (M := (ideal σ R).primeCompl) fun _ hp =>
    mem_nonZeroDivisors_of_ne_zero fun e => hp (e.symm ▸ Ideal.zero_mem _)

variable {k : Type} [Field k]

/-- k(t) maps into the Gauss ring over k. -/
def rat : FractionRing (MvPolynomial σ k) →+* Gauss σ k :=
  IsLocalization.lift (g := poly) (M := nonZeroDivisors _) (by
    intro p
    rw [unit_poly]
    by_contra! h
    apply nonZeroDivisors.coe_ne_zero p
    ext i
    simpa [isUnit_iff_ne_zero] using h i)

lemma rat_poly (p : MvPolynomial σ k) :
    rat (algebraMap _ (FractionRing _) p) = poly p :=
  IsLocalization.lift_eq _ _

/-- Reduced pair condition, phrased as a syzygy condition. -/
def ReducedPair {A : Type} [CommRing A] (a b : A) : Prop :=
  ∀ d, b ∣ a * d → b ∣ d

lemma ReducedPair.loc {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] (inj : Function.Injective (algebraMap A B))
    {a b : A} (h : ReducedPair a b) :
    ReducedPair (algebraMap A B a) (algebraMap A B b) := by
  rintro d ⟨c, e⟩
  obtain ⟨d', c', s, hd, hc⟩ := IsLocalization.surj₂ M B d c
  have e' : a * d' = b * c' := by
    apply inj
    rw [map_mul, map_mul, ← hd, ← hc, ← mul_assoc, e, mul_assoc]
  have := map_dvd (algebraMap A B) (h d' ⟨c', e'⟩)
  rw [← hd, (IsLocalization.map_units B s).dvd_mul_right] at this
  exact this

/-- A pair presenting a Gauss fraction, with primitive denominator. -/
structure Presents (x : Gauss σ R) (a b : MvPolynomial σ R) : Prop where
  unit : IsUnit (poly b)
  eqn : poly a = x * poly b

lemma Presents.map {x : Gauss σ R} {a b : MvPolynomial σ R}
    (h : Presents x a b) (φ : R →+* S) :
    Presents (map σ φ x) (MvPolynomial.map φ a) (MvPolynomial.map φ b) := by
  constructor
  · rw [← map_poly]; exact h.unit.map _
  · rw [← map_poly, ← map_poly, h.eqn, map_mul]

variable [IsDomain R]

omit [IsDomain R] in
lemma exists_reduced [UniqueFactorizationMonoid R] (x : Gauss σ R) :
    ∃ a b, Presents x a b ∧ ReducedPair a b := by
  obtain ⟨⟨a, b, hb⟩, e⟩ := IsLocalization.surj (ideal σ R).primeCompl x
  change x * poly b = poly a at e
  have hu := (unit_poly b).mpr (primitive_iff.mp hb)
  obtain ⟨a, b, c, h, rfl, rfl⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' a b (fun h => hu.ne_zero (by rw [h, map_zero]))
  rw [map_mul, (Commute.all ..).isUnit_mul_iff] at hu
  rw [map_mul, map_mul, mul_left_comm] at e
  exact ⟨a, b, ⟨hu.2, hu.1.mul_right_inj.mp e.symm⟩,
    fun _ => h.symm.dvd_of_dvd_mul_left⟩

lemma reduced_unique {x : Gauss σ R} {a b c d : MvPolynomial σ R}
    (hp : Presents x a b) (hr : ReducedPair a b)
    (hq : Presents x c d) (hs : ReducedPair c d) :
    ∃ u : Rˣ, C (u:R) * a = c ∧ C (u:R) * b = d := by
  have e : a * d = c * b := by
    apply poly_injective
    rw [map_mul, map_mul, hp.eqn, hq.eqn, mul_right_comm]
  obtain ⟨v, hv⟩ := associated_of_dvd_dvd
    (hr d (by rw [e]; simp)) (hs b (by rw [← e]; simp))
  obtain ⟨u, hu, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp v.isUnit
  have nb : b ≠ 0 := fun h => hp.unit.ne_zero (by rw [h, map_zero])
  rw [he, mul_comm] at hv
  exact ⟨hu.unit, mul_right_cancel₀ nb (by rw [← e, ← hv]; ac_rfl), hv⟩

attribute [local instance] MvPolynomial.algebraMvPolynomial in
omit [IsDomain R] [IsLocalRing R] in
lemma reduced_map_fraction {S : Type} [CommRing S] [Algebra R S] [IsFractionRing R S]
    {a b : MvPolynomial σ R} (h : ReducedPair a b) :
    ReducedPair (MvPolynomial.map (algebraMap R S) a)
      (MvPolynomial.map (algebraMap R S) b) :=
  h.loc (B := MvPolynomial σ S) ((nonZeroDivisors R).map C)
    (MvPolynomial.map_injective _ (IsFractionRing.injective R S))

end Gauss
end OAI.NumberTheory.Transcendence.AGp.Coverage
