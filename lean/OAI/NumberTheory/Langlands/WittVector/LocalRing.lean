module

public import OAI.NumberTheory.Langlands.WittVector.Unit
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

public section
namespace OAI.NumberTheory.Langlands.WittVector
open _root_.WittVector

variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [AG.ZeroCast R p]

lemma isLocalHom_constantCoeff : IsLocalHom (constantCoeff : WittVector p R →+* R) :=
  ⟨fun x => (isUnit_iff_coeff_zero x).mpr⟩

lemma isLocalRing [IsLocalRing R] : IsLocalRing (WittVector p R) := by
  have := isLocalHom_constantCoeff p R
  exact constantCoeff.domain_isLocalRing

end OAI.NumberTheory.Langlands.WittVector
