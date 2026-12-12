module

public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
public import OAI.NumberTheory.Transcendence.Geo.Betti.FinType
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
import OAI.NumberTheory.Transcendence.Geo.Along.HBC
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Vanish

/-! # Finiteness of Betti cohomology of cells

This file applies the finite type theorem for singular cohomology,
obtained on spaces contributing to cell cohomology using
Mayer--Vietoris induction (or finite simplicial approximation).
-/

public section

namespace OAI.NumberTheory.Transcendence.Cell

open Betti CategoryTheory AlgebraicGeometry

section

variable {C : Type*} [Category* C] (X : Cell C) (F : C ⥤ TopCat.{0})
    (h : ∀ j, MVFinite (F.obj (X.X j)))

include h

section

variable (R A : Type) [Ring R] [AddCommGroup A]

lemma finite_support_HS :
    {n | ¬ Subsingleton (X.HS F A n)}.Finite :=
  X.finite_support_H (fun j => (h j).finite_support A)

variable [Module R A]

lemma isNoetherian_HS [IsNoetherian R A] (n : ℤ) :
    IsNoetherian R (X.HS F A n) :=
  X.isNoetherian_H R (fun j => (h j).isNoetherian R A _)

lemma finite_HS [IsNoetherianRing R] [Module.Finite R A] (n : ℤ) :
    Module.Finite R (X.HS F A n) :=
  X.finite_H R (fun j => (h j).finite R A _)

end

variable {R S A B : Type} [CommRing R] [CommRing S]
  [AddCommGroup A] [AddCommGroup B] [Module R A] [Module S B]
  {σ : R →+* S} (flat : σ.Flat) (φ : A →+ B) (bc : IsBC σ φ)

include flat bc

lemma hbc_viaPost : (X.cohNat (viaPost F φ)).HBC σ :=
  X.hbc_cohNat _ flat (fun j => (h j).hbc_post flat φ bc)

lemma isBC_postS (n : ℤ) : IsBC σ (X.postS F n φ) :=
  (X.hbc_viaPost F h flat φ bc).isBC n

omit bc in
lemma isBC_coeffS (n : ℤ) : IsBC σ (X.coeffS F n σ) :=
  X.isBC_postS F h flat _ (.ringHom σ) n

end

variable [AnRegular] {S : Scheme.{0}} (X : Cell (SFT S)) (s : S.pt ℂ)

lemma finite_support_HB (A : Type) [AddCommGroup A] :
    {n | ¬ Subsingleton (X.HB s A n)}.Finite :=
  X.finite_support_HS _ (fun j => (X.X j).mvFinite s) A

theorem HBFinite.assemblyStep : HBFinite where
  finite X s i R _ _ := X.finite_HS _ (fun j => (X.X j).mvFinite s) R R i
  bc X s i _R _A _ _ _ _ _ :=
    IsBC.isBaseChange
      (X.isBC_coeffS _ (fun j => (X.X j).mvFinite s)
        (RingHom.flat_algebraMap_iff.mpr inferInstance) i)

end OAI.NumberTheory.Transcendence.Cell
