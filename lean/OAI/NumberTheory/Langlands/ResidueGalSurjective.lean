module

public import OAI.NumberTheory.Langlands.ResidueGal
public import OAI.NumberTheory.Langlands.TeichmullerRepresentatives
public import OAI.NumberTheory.Langlands.LocalFieldDegree
public import OAI.NumberTheory.Langlands.FiniteFrob

import all OAI.NumberTheory.Langlands.LocalFieldDegree
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Surjectivity of the residue Galois homomorphism

The fixed subfield computation is particularly short with
Teichmüller representatives.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open IsLocalRing

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

section

variable (L : Type) [NormedField L] [IsUltrametricDist L] [Algebra K L]
  [NormSMulClass K L]

omit [IsUltrametricDist K] in
lemma hasTeich_of_algebraic [Algebra.IsAlgebraic K L] : HasTeich L where
  exists_teich x := by
    obtain ⟨E, h, y, rfl⟩ := residue_fin K L x
    refine ⟨algebraMap (integers E) (integers L) (teich E y), ?_, (isTeich_teich y).map _⟩
    rw [← ResidueField.algebraMap_residue, residue_teich]

lemma integers.gal_teich [Algebra.IsAlgebraic K L] [HasTeich L]
    (σ : Gal(L/K)) (x : resField L) :
    integers.gal K L σ (teich L x) = teich L (residueGal K L σ x) := by
  apply IsTeich.ext _ (isTeich_teich _)
  · rw [residue_teich, ← residueGal_residue, residue_teich]
  · let e := (integers.gal K L σ).toRingEquiv
    have : IsLocalHom e.toRingHom := ⟨fun x hx ↦ by
      change IsUnit (e x) at hx
      simpa only [RingEquiv.symm_apply_apply] using hx.map e.symm⟩
    exact (isTeich_teich x).map e.toRingHom

theorem residueGal_surjective [IsGalois K L] : Function.Surjective (residueGal K L) := by
  let := hasTeich_of_algebraic K L
  apply surjective_to_gal_of_fixed
  intro x hx
  have ht (σ : Gal(L/K)) : σ (teich L x) = teich L x := by
    rw [← integers.coe_gal, integers.gal_teich, hx]
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_bot_iff_fixed _).mpr ht
  change algebraMap K L a = _ at ha
  have ai : a ∈ integers K := by
    rw [mem_integers, ← norm_algebraMap'' (L := L), ha]
    exact (teich L x).prop
  refine ⟨residue (integers K) ⟨a, ai⟩, ?_⟩
  have e : algebraMap (integers K) (integers L) ⟨a, ai⟩ = teich L x :=
    Subtype.ext ha
  rw [ResidueField.algebraMap_residue, e, residue_teich]

end

instance : HasTeich (AlgClosure K) := hasTeich_of_algebraic K _

lemma residueGal_eq_frob (σ : AbsGal K) :
    residueGal K (AlgClosure K) σ =
      ZHat.frob _ _ (AbsGal.degree K σ) := by
  rw [← ZHat.frobEquiv_apply]
  exact ((ZHat.frobEquiv _ _).apply_symm_apply _).symm

end OAI.NumberTheory.Langlands
