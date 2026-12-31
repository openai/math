module

public import OAI.ArithmeticGeometry.Langlands.InvertP
public import OAI.NumberTheory.Langlands.Witt.Basic
public import Mathlib.RingTheory.WittVector.Frobenius

/-!
# Rational Witt ring

`Witt.Laurent p R` is the localization of `WittVector p R` away from `p`.
Its implementation is hidden so as to keep definitional equality cheap.
-/

noncomputable section

@[expose] public section

universe u

namespace OAI.NumberTheory.Langlands.Witt
open AG

variable (p : ℕ) [Fact p.Prime]

/-- Model data for the rational Witt ring. -/
structure LaurentModel (R : Type u) [CommRing R] where
  Carrier : Type u
  [ring : CommRing Carrier]
  [algebra : Algebra (WittVector p R) Carrier]
  [loc : IsLocalization.Away (p : WittVector p R) Carrier]

/-- A model of the rational Witt ring. -/
opaque laurentModel (R : Type u) [CommRing R] : LaurentModel p R :=
  { Carrier := Localization.Away (p : WittVector p R) }

/-- The rational Witt ring. For perfect `R` of characteristic `p`, these are Laurent
expansions in `p` with Teichmüller coefficients. -/
def Laurent (R : Type u) [CommRing R] := (laurentModel p R).Carrier

namespace Laurent

open ArithmeticGeometry.Langlands

variable {p} {R S : Type*} [CommRing R] [CommRing S]

instance : CommRing (Laurent p R) := (laurentModel p R).ring

instance : Algebra (WittVector p R) (Laurent p R) := (laurentModel p R).algebra

instance : IsLocalization.Away (p : WittVector p R) (Laurent p R) :=
  (laurentModel p R).loc

/-- Inclusion of the Witt ring. -/
abbrev of : WittVector p R →+* Laurent p R := algebraMap _ _

lemma isUnit_p : IsUnit (p : Laurent p R) := by
  rw [← map_natCast (of (p := p) (R := R))]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- `p` as a unit. -/
def pu (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] : (Laurent p R)ˣ :=
  isUnit_p.unit

@[simp] lemma coe_pu : (pu p R : Laurent p R) = p := rfl

lemma hom_ext {T : Type*} [CommSemiring T] {f g : Laurent p R →+* T}
    (h : ∀ x, f (of x) = g (of x)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p R)) (RingHom.ext h)

instance [Subsingleton R] : Subsingleton (Laurent p R) :=
  (of (p := p) (R := R)).codomain_trivial

/-- Teichmüller lifts. -/
def teich (p : ℕ) [Fact p.Prime] : R →*₀ Laurent p R where
  toFun x := of (WittVector.teichmuller p x)
  map_zero' := by simp
  map_one' := by simp
  map_mul' := by intros; simp

lemma teich_def (x : R) : teich p x = of (WittVector.teichmuller p x) := rfl

/-- Functorial map of rational Witt rings. -/
def map (f : R →+* S) : Laurent p R →+* Laurent p S :=
  IsLocalization.Away.lift (g := of.comp (WittVector.map f)) (p : WittVector p R)
    (by rw [map_natCast]; exact isUnit_p)

@[simp]
lemma map_of (f : R →+* S) (x : WittVector p R) :
    map f (of x) = of (WittVector.map f x) :=
  IsLocalization.Away.lift_eq _ _ _

example (f : R →+* S) (x : WittVector p R) :
    map f (algebraMap _ (Laurent p R) x) = of (WittVector.map f x) := by simp

@[simp] lemma map_teich (f : R →+* S) (x : R) :
    map f (teich p x) = teich p (f x) := by simp [teich_def]

@[simp] lemma map_id : map (RingHom.id R) = RingHom.id (Laurent p R) := by
  apply hom_ext; simp

lemma map_comp {T : Type*} [CommRing T] (f : S →+* T) (g : R →+* S) :
    map (p := p) (f.comp g) = (map f).comp (map g) := by
  apply hom_ext; intro; simp; rfl

/-- Transport a ring equivalence. -/
def congr (e : R ≃+* S) : Laurent p R ≃+* Laurent p S :=
  RingEquiv.ofRingHom (map e.toRingHom) (map e.symm.toRingHom)
    (by rw [← map_comp]; convert map_id; simp)
    (by rw [← map_comp]; convert map_id; simp)

section Perfect

variable [ZeroCast R p] [PerfectRing R p]

/-- Witt Frobenius automorphism. -/
def frob : Laurent p R ≃+* Laurent p R :=
  congr (pfrobEquiv R p)

@[simp] lemma frob_of (x : WittVector p R) :
    frob (of x) = of (WittVector.map (pfrob R p) x) :=
  map_of (pfrob R p) _

@[simp] lemma frob_teich (x : R) : frob (teich p x) = teich p (x^p) :=
  map_teich (pfrob R p) _

end Perfect

section Padic

variable [ZeroCast R p]

instance : Algebra ℤ_[p] (Laurent p R) :=
  (of.comp (algebraMap ℤ_[p] (WittVector p R))).toAlgebra

instance : IsScalarTower ℤ_[p] (WittVector p R) (Laurent p R) :=
  .of_algebraMap_eq' rfl

/-- There is a unique such hom; keep its construction opaque. -/
opaque rationalCoeff :
    {f : ℚ_[p] →+* Laurent p R // algebraMap ℤ_[p] (Laurent p R) =
      f.comp (algebraMap ℤ_[p] ℚ_[p])} := by
  have := padicIsLocalization p
  have h : IsUnit (algebraMap ℤ_[p] (Laurent p R) p) := by rw [map_natCast]; exact isUnit_p
  exact ⟨IsLocalization.Away.lift _ h, (IsLocalization.Away.lift_comp _ h).symm⟩

instance : Algebra ℚ_[p] (Laurent p R) :=
  rationalCoeff.val.toAlgebra

instance : IsScalarTower ℤ_[p] ℚ_[p] (Laurent p R) :=
  .of_algebraMap_eq' rationalCoeff.property

variable [ZeroCast S p]

@[simp] lemma map_algebraMap_int (f : R →+* S) (x : ℤ_[p]) :
    map f (algebraMap _ (Laurent p R) x) = algebraMap _ _ x := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] (WittVector p R), map_of,
    IsScalarTower.algebraMap_apply ℤ_[p] (WittVector p S) (Laurent p S), Witt.map_algebraMap]

@[simp] lemma map_algebraMap (f : R →+* S) (x : ℚ_[p]) :
    map f (algebraMap _ (Laurent p R) x) = algebraMap _ _ x := by
  suffices (map f).comp (algebraMap ℚ_[p] (Laurent p R)) = algebraMap _ _ by exact DFunLike.congr_fun this x
  have := padicIsLocalization p
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ_[p]))
  rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  exact RingHom.ext fun _ => map_algebraMap_int _ _

@[simp] lemma frob_algebraMap [PerfectRing R p] (x : ℚ_[p]) :
    frob (algebraMap _ (Laurent p R) x) = algebraMap _ _ x :=
  map_algebraMap (pfrob R p) x

end Padic

end Laurent
end OAI.NumberTheory.Langlands.Witt
