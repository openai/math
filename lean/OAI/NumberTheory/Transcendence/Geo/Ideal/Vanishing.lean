module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.Sp

/-! # Vanishing ideals under open restriction and in affine charts -/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

lemma comap_radical_of_open (f : X ⟶ Y) [IsOpenImmersion f]
    (I : Y.IdealSheafData) :
    I.radical.comap f = (I.comap f).radical := by
  ext U : 2
  rw [ideal_comap_of_isOpenImmersion, radical_ideal, radical_ideal,
    ideal_comap_of_isOpenImmersion]
  exact Ideal.comap_radical ..

lemma comap_vanishingIdeal_of_open (f : X ⟶ Y) [IsOpenImmersion f]
    (Z : Closeds Y) :
    (vanishingIdeal Z).comap f = vanishingIdeal (Z.preimage f.continuous) := by
  have h := comap_radical_of_open f (vanishingIdeal Z)
  rw [← vanishingIdeal_support, ← vanishingIdeal_support, support_comap] at h
  exact h

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Sp

open Scheme.IdealSheafData

variable {R : Type u} [CommRing R]

lemma vanishingIdeal_eq_ideal (Z : Closeds (Sp R)) :
    vanishingIdeal Z = ideal (PrimeSpectrum.vanishingIdeal (Z : Set (Sp R))) := by
  apply eq_of_forall_le_iff
  intro J
  obtain ⟨I, rfl⟩ := ideal_surjective J
  rw [ideal_le_ideal, ← le_support_iff_le_vanishingIdeal]
  change (Z : Set (Sp R)) ⊆ _ ↔ _
  rw [coe_support_ideal]
  exact PrimeSpectrum.subset_zeroLocus_iff_le_vanishingIdeal ..

lemma radical_spIdeal (I : Ideal R) :
    (ideal I).radical = ideal I.radical := by
  rw [← vanishingIdeal_support, vanishingIdeal_eq_ideal, coe_support_ideal,
    PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]

end AlgebraicGeometry.Sp
