module

public import OAI.NumberTheory.Transcendence.Geo.Log.Family
public import OAI.NumberTheory.Transcendence.Geo.Log.StrictBasis
public import OAI.NumberTheory.Transcendence.Geo.Log.Wedge
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-! # Relative differentials of a strict smooth morphism

Stalkwise coordinate bases, rank bounds, and spanning by global
differentials on affines.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace Diff

lemma span_rel_dx_localization {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {P : Prelog A} {Q : Prelog B} {φ : P.Hom Q f} (s : φ.IsStrict)
    [Algebra C B] (S : Submonoid C) [IsLocalization S B] :
    Submodule.span B (Set.range ((rel φ).dx ∘ algebraMap C B)) = ⊤ := by
  let M := Submodule.span B (Set.range ((rel φ).dx ∘ algebraMap C B))
  have z (c : C) : M.mkQ ((rel φ).dx (algebraMap C B c)) = 0 :=
    (Submodule.Quotient.mk_eq_zero M).mpr (Submodule.subset_span ⟨c,rfl⟩)
  suffices M.mkQ = 0 by
    simpa using congrArg LinearMap.ker this
  refine omega_ext_strict s (fun b => ?_) (by simp)
  obtain ⟨⟨a,t⟩, e⟩ := IsLocalization.surj S b
  apply (IsLocalization.map_units B t).smul_eq_zero.mp
  have h := z a
  rw [← e, dx_mul, map_add, map_smul, map_smul, z, smul_zero, zero_add] at h
  exact h

end Diff

namespace LogFam

open Module

variable {S : LogSch} (A : LogFam S) {x : A.X}

/-- A coordinate basis for the strict relative differentials. -/
def strictBasis (s : (A.π.log.stalk x).IsStrict) {ι : Type*} {z : ι → A.X.Os x}
    (c : A.π.hom.Chart x z) : Basis ι (A.X.Os x) (A.diff.stalk x).Omega :=
  c.formal.relBasis s

lemma strictBasis_apply (s : (A.π.log.stalk x).IsStrict) {ι : Type*} {z : ι → A.X.Os x}
    (c : A.π.hom.Chart x z) (i) :
    A.strictBasis s c i = (A.diff.stalk x).dx (z i) :=
  c.formal.relBasis_apply s i

lemma exists_strict_basis (s : (A.π.log.stalk x).IsStrict) (h : A.π.hom.SmoothAt x) :
    Nonempty (Basis (Fin (A.π.hom.rdim x)) (A.X.Os x) (A.diff.stalk x).Omega) := by
  obtain ⟨z,c⟩ := h.exists_chart
  exact ⟨A.strictBasis s c⟩

lemma piece_subsingleton_of_strict (s : (A.π.log.stalk x).IsStrict)
    (h : A.π.hom.SmoothAt x) {i : ℤ} (hi : A.π.hom.rdim x < i) :
    Subsingleton ((A.diff.stalk x).cdga.Piece i) := by
  obtain ⟨b⟩ := A.exists_strict_basis s h
  apply Diff.piece_subsingleton _ b
  simpa

lemma span_dx_of_strict (s : (A.π.log.stalk x).IsStrict)
    {U : A.X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) :
    Submodule.span (A.X.Os x)
      (Set.range ((A.diff.stalk x).dx ∘ A.X.germOs U x hx)) = ⊤ := by
  let := (A.X.germOs U x hx).toAlgebra
  let p := (hU.primeIdealOf ⟨x,hx⟩).asIdeal
  have : IsLocalization.AtPrime (A.X.Os x) p := hU.isLocalization_stalk ⟨x,hx⟩
  exact Diff.span_rel_dx_localization (B := A.X.Os x) s p.primeCompl

end LogFam
end OAI.NumberTheory.Transcendence
