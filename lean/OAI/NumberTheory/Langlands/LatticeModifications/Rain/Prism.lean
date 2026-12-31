module

public import OAI.NumberTheory.Langlands.AG.SpacePoint
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.NumberTheory.Langlands.AG.PointEq

/-!
# Geometric points and pixel tests
-/

@[expose] public noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rain
open AG AG.Space

structure Prism (k : Type) [CommRing k] where
  K : Type
  [field : Field K]
  [acl : IsAlgClosed K]
  [alg : Algebra k K]

attribute [instance] Prism.field Prism.acl Prism.alg

variable {k : Type} [CommRing k]
variable {A B : CommAlgCat.{0} k}

namespace Prism
variable (P Q : Prism k)

abbrev R : CommAlgCat.{0} k := CommAlgCat.of k P.K

def star : PrimeSpectrum P.R := (⊥ : PrimeSpectrum P.K)

lemma star_eq (p : PrimeSpectrum P.R) : p = P.star :=
  Subsingleton.elim (α := PrimeSpectrum P.K) _ _

lemma isField : IsField P.R := Field.toIsField P.K

lemma of_prime (p : PrimeSpectrum A) :
    ∃ (P : Prism k) (φ : A ⟶ P.R), primeMap φ P.star = p := by
  let L := p.asIdeal.ResidueField
  let P : Prism k := { K := AlgebraicClosure L }
  let f : residueAlg p ⟶ P.R :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k L (AlgebraicClosure L))
  exact ⟨P, toResidue p ≫ f, by rw [primeMap_comp, primeMap_toResidue]⟩

variable {X : Space k}

lemma extends_prime (φ : A ⟶ P.R) (f : A ⟶ B) (p : PrimeSpectrum B)
    (h : primeMap φ P.star = primeMap f p) :
    ∃ (Q : Prism k) (g : P.R ⟶ Q.R) (ψ : B ⟶ Q.R),
      φ ≫ g = f ≫ ψ ∧ primeMap ψ Q.star = p := by
  obtain ⟨T, a, b, t, e, -, h⟩ := amalgamate_prime φ f _ _ h
  obtain ⟨Q, k, hk⟩ := of_prime t
  exact ⟨Q, a ≫ k, b ≫ k, by rw [← Category.assoc, ← Category.assoc, e],
    by rw [primeMap_comp,hk,h]⟩

lemma of_point (p : X.Pt) :
    ∃ (P : Prism k) (x : X P.R), point x P.star = p := by
  cases p with
  | point A x p =>
    obtain ⟨P, φ, h⟩ := of_prime p
    exact ⟨P, X.map φ x, by rw [point_map,h]⟩

lemma common (x : X P.R) (y : X Q.R) (h : point x P.star = point y Q.star) :
    ∃ (T : Prism k) (φ : P.R ⟶ T.R) (ψ : Q.R ⟶ T.R),
      X.map φ x = X.map ψ y := by
  obtain ⟨A,a,b,p,-,-,e⟩ := (point_eq_iff ..).mp h
  obtain ⟨T,f,_⟩ := of_prime p
  exact ⟨T,a ≫ f, b ≫ f, by rw [X.map_comp,X.map_comp,e]⟩

end Prism

/-- Assignment on geometric points. -/
structure Pixel (X : Space k) (β : Type*) where
  see (P : Prism k) : X P.R → β
  map (P Q) (φ : P.R ⟶ Q.R) (x) :
    see Q (X.map φ x) = see P x

namespace Pixel
variable {X : Space k} {β : Type*} (t : Pixel X β)

lemma exists_image (p : X.Pt) :
    ∃ b, ∀ P x, point x P.star = p → t.see P x = b := by
  obtain ⟨P,x,rfl⟩ := Prism.of_point p
  refine ⟨t.see P x, fun Q y h => ?_⟩
  obtain ⟨T,a,b,e⟩ := Q.common P y x h
  rw [← t.map Q T a,← t.map P T b,e]

def image (p : X.Pt) : β := (t.exists_image p).choose

lemma image_point (P x) : t.image (point x P.star) = t.see P x :=
  ((t.exists_image _).choose_spec P x rfl).symm

def sample (x : X A) : PrimeSpectrum A → β := fun p => t.image (point x p)

lemma sample_prime (x : X A) (P) (φ : A ⟶ P.R) :
    t.sample x (primeMap φ P.star) = t.see P (X.map φ x) := by
  rw [← t.image_point, point_map]; rfl

end Pixel

end OAI.NumberTheory.Langlands.LatticeModifications.Rain
