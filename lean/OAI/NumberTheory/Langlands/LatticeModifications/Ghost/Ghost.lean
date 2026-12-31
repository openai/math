module

import Mathlib.RingTheory.WittVector.Domain
public import OAI.NumberTheory.Langlands.Witt.Laurent
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# A device to rigidify lattices

The `Ghost` ring of `A` is the product of the rational Witt rings of its
residue fields (not the ghost components used to define Witt operations).
We will impose auxiliary bases of vector bundles after extension to this ring.
This is to implement stack-like calculations using space-valued functors, with
strict functoriality; choices of such bases can be interpolated freely.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.OAI.NumberTheory.Langlands.Witt

/-- The product of rational Witt rings of residue fields. -/
def Ghost (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : Type :=
  (x : PrimeSpectrum A) → Laurent p x.asIdeal.ResidueField

namespace Ghost

variable {p : ℕ} [Fact p.Prime]
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

@[no_expose] instance : CommRing (Ghost p A) := by unfold Ghost; infer_instance

@[no_expose] instance : Algebra (Laurent p A) (Ghost p A) :=
  (RingHom.pi fun x : PrimeSpectrum A ↦
    Laurent.map (p := p) (algebraMap A x.asIdeal.ResidueField)).toAlgebra

@[no_expose] instance : Algebra (WittVector p A) (Ghost p A) :=
  ((algebraMap (Laurent p A) (Ghost p A)).comp Laurent.of).toAlgebra

instance : IsScalarTower (WittVector p A) (Laurent p A) (Ghost p A) :=
  .of_algebraMap_eq' rfl

/-- Evaluation at a point. -/
def eval (x : PrimeSpectrum A) : Ghost p A →+* Laurent p x.asIdeal.ResidueField :=
  Pi.evalRingHom (fun x : PrimeSpectrum A ↦ Laurent p x.asIdeal.ResidueField) x

/-- Constructor from a family indexed by points. -/
def mk (f : ∀ x : PrimeSpectrum A, Laurent p x.asIdeal.ResidueField) : Ghost p A := f

@[simp] lemma eval_mk (x : PrimeSpectrum A)
    (f : ∀ x : PrimeSpectrum A, Laurent p x.asIdeal.ResidueField) :
    eval x (mk f) = f x := by rfl

@[ext] lemma ext {a b : Ghost p A} (h : ∀ x, eval x a = eval x b) : a = b := funext h

@[simp] lemma eval_laurent (x : PrimeSpectrum A) (a : Laurent p A) :
    eval x (algebraMap _ _ a) = Laurent.map (algebraMap A _) a := by rfl

@[simp] lemma eval_witt (x : PrimeSpectrum A) (a : WittVector p A) :
    eval x (algebraMap _ _ a) = Laurent.of (WittVector.map (algebraMap A _) a) :=
  Laurent.map_of _ _

/-- Functoriality on the product rings. -/
def map (f : A →+* B) : Ghost p A →+* Ghost p B :=
  RingHom.pi fun y : PrimeSpectrum B ↦
    (Laurent.map (p := p)
      (Ideal.ResidueField.map (PrimeSpectrum.comap f y).asIdeal y.asIdeal f rfl)).comp
      (eval (PrimeSpectrum.comap f y))

lemma eval_map (f : A →+* B) (a : Ghost p A) {x : PrimeSpectrum A} {y : PrimeSpectrum B}
    (h : PrimeSpectrum.comap f y = x) :
    eval y (map f a) = Laurent.map (Ideal.ResidueField.map _ _ f
      (congrArg PrimeSpectrum.asIdeal h.symm)) (eval x a) := by
  subst h
  rfl

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma map_laurent (f : A →+* B) (a : Laurent p A) :
    map (p := p) f (algebraMap _ _ a) = algebraMap _ _ (Laurent.map f a) := by
  ext y
  rw [eval_map _ _ rfl, eval_laurent, eval_laurent, ← RingHom.comp_apply,
    ← Laurent.map_comp, ← RingHom.comp_apply (Laurent.map (algebraMap B _)),
    ← Laurent.map_comp]
  congr 2
  ext
  simp only [RingHom.comp_apply, Ideal.ResidueField.map_algebraMap]

@[simp] lemma map_witt (f : A →+* B) (a : WittVector p A) :
    map (p := p) f (algebraMap _ _ a) = algebraMap _ _ (WittVector.map f a) := by
  rw [IsScalarTower.algebraMap_apply _ (Laurent p A), map_laurent, Laurent.map_of]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma map_id :
    map (RingHom.id A) = RingHom.id (Ghost p A) := by
  ext a x
  rw [eval_map _ _ (show PrimeSpectrum.comap (RingHom.id A) x = x from rfl)]
  have e : Ideal.ResidueField.map x.asIdeal x.asIdeal (RingHom.id A) rfl =
      RingHom.id _ := by ext; simp
  rw [e, Laurent.map_id]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma map_comp (g : B →+* C) (f : A →+* B) :
    map (p := p) (g.comp f) = (map g).comp (map f) := by
  ext a z
  rw [RingHom.comp_apply, eval_map g _ rfl, eval_map f _ rfl,
    eval_map _ _ (show PrimeSpectrum.comap (g.comp f) z =
      PrimeSpectrum.comap f (PrimeSpectrum.comap g z) from rfl)]
  symm
  rw [← RingHom.comp_apply, ← Laurent.map_comp]
  congr 2
  ext
  simp only [RingHom.comp_apply, Ideal.ResidueField.map_algebraMap]

open AG

lemma witt_injective (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [ZeroCast A p]
    [PerfectRing A p] : Function.Injective (algebraMap (WittVector p A) (Ghost p A)) := by
  have : IsReduced A := by
    rw [isReduced_iff_pow_one_lt p (Fact.out : p.Prime).one_lt]
    exact fun a h ↦ (pfrobEquiv A p).injective (h.trans (map_zero _).symm)
  rw [injective_iff_map_eq_zero]
  intro a ha
  ext n
  rw [WittVector.zero_coeff]
  apply IsNilpotent.eq_zero
  rw [← mem_nilradical, PrimeSpectrum.nilradical_eq_iInf, Ideal.mem_iInf]
  intro x
  let K := x.asIdeal.ResidueField
  have := ZeroCast.algebra A K p
  have := ZeroCast.charP K p
  have inj : Function.Injective (Laurent.of (p := p) (R := K)) :=
    IsLocalization.injective _
      (powers_le_nonZeroDivisors_of_noZeroDivisors (WittVector.p_nonzero p K))
  have h : WittVector.map (algebraMap A K) a = 0 := by
    apply inj
    rw [← eval_witt x a, ha, map_zero, map_zero]
  rw [← Ideal.algebraMap_residueField_eq_zero]
  change algebraMap A K (a.coeff n) = 0
  simpa using congrArg (fun b ↦ b.coeff n) h

end Ghost
end OAI.NumberTheory.Langlands.LatticeModifications
