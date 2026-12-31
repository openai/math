module

public import OAI.NumberTheory.Langlands.AG.PerfectionBasic
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.RingTheory.WittVector.Compare

/-!
# Canonical p-adic coefficients in Witt rings
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Witt
open AG

variable (p : ℕ) [Fact p.Prime]

/-- Hidden inside the definition of `padicCoeff` to control unfolding. -/
opaque padicCoeffAux : {f : ℤ_[p] ≃+* WittVector p (ZMod p) //
    f = (WittVector.equiv p).symm} := ⟨_,rfl⟩

/-- The canonical identification with Witt vectors. -/
public def padicCoeff : ℤ_[p] ≃+* WittVector p (ZMod p) := (padicCoeffAux p).val

public theorem padicCoeff_eq : padicCoeff p = (WittVector.equiv p).symm :=
  (padicCoeffAux p).property

@[expose] public section

variable {p} {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

instance [Subsingleton R] : Subsingleton (WittVector p R) :=
  ⟨fun x y => by ext; exact Subsingleton.elim ..⟩

section Padic

variable [ZeroCast R p]

omit [Fact p.Prime] in
theorem dvd_char : ringChar R ∣ p :=
  ringChar.dvd (ZeroCast.eq_zero R p)

/-- p-adic coefficients enter via Witt vectors of the prime field. -/
instance : Algebra ℤ_[p] (WittVector p R) :=
  ((WittVector.map (ZMod.castHom dvd_char R)).comp (padicCoeff p).toRingHom).toAlgebra

@[simp]
lemma map_algebraMap [ZeroCast S p] (f : R →+* S) (a : ℤ_[p]) :
    WittVector.map f (algebraMap ℤ_[p] (WittVector p R) a) =
      algebraMap ℤ_[p] (WittVector p S) a := by
  ext i
  change (f.comp (ZMod.castHom dvd_char R)) ((padicCoeff p a).coeff i) =
    ZMod.castHom dvd_char S ((padicCoeff p a).coeff i)
  rw [Subsingleton.elim (f.comp _) (ZMod.castHom dvd_char S)]

end Padic

section Algebra

variable [Algebra R S]

instance instAlgebra : Algebra (WittVector p R) (WittVector p S) :=
  (WittVector.map (algebraMap R S)).toAlgebra

example : instAlgebra (p := p) (R := R) (S := R) = Algebra.id _ := rfl

lemma algebraMap_eq_map : algebraMap (WittVector p R) (WittVector p S) =
    WittVector.map (algebraMap R S) := rfl

@[simp]
lemma algebraMap_coeff (x : WittVector p R) (i : ℕ) :
    (algebraMap _ (WittVector p S) x).coeff i = algebraMap R S (x.coeff i) := rfl

instance [ZeroCast R p] [ZeroCast S p] :
    IsScalarTower ℤ_[p] (WittVector p R) (WittVector p S) :=
  .of_algebraMap_eq' <| by ext a : 1; exact (map_algebraMap _ a).symm

instance [Algebra S T] [Algebra R T] [IsScalarTower R S T] :
    IsScalarTower (WittVector p R) (WittVector p S) (WittVector p T) :=
  .of_algebraMap_eq' <| by ext x i; exact IsScalarTower.algebraMap_apply R S T _

end Algebra

end
end OAI.NumberTheory.Langlands.Witt
