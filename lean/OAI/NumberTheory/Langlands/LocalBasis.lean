module

public import OAI.NumberTheory.Langlands.AG.Bund
public import OAI.NumberTheory.Langlands.AG.SchemeDefs
public import OAI.NumberTheory.Langlands.AG.Away
import OAI.NumberTheory.Langlands.AG.SpaceScheme
public import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

/-!
# Local triviality of bundles
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands

open TensorProduct

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

lemma FiniteProjective.basis_away (h : FiniteProjective R M) (p : PrimeSpectrum R) :
    ∃ s, s ∉ p.asIdeal ∧ Nonempty (Module.Basis (Fin (Module.rankAtStalk M p))
      (Localization.Away s) (Localization.Away s ⊗[R] M)) := by
  cases h
  have := Module.finitePresentation_of_projective R M
  let S := p.asIdeal.primeCompl
  let A := Localization.AtPrime p.asIdeal
  have : Module.Free A (LocalizedModule S M) :=
    Module.mem_freeLocus.mp (by rw [Module.freeLocus_eq_univ]; exact Set.mem_univ p)
  obtain ⟨s,hs,b,-⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
    S (LocalizedModule.mkLinearMap S M) A (Module.finBasis A (LocalizedModule S M))
  exact ⟨s, hs, ⟨b.map (LocalizedModule.isBaseChange _ _).equiv.symm⟩⟩

lemma HasRank.basis_away {n : ℕ} (h : HasRank R M n) (p : PrimeSpectrum R) :
    ∃ s, s ∉ p.asIdeal ∧ Nonempty (Module.Basis (Fin n)
      (Localization.Away s) (Localization.Away s ⊗[R] M)) := by
  rw [← h.rank p]
  exact h.toFiniteProjective.basis_away p

namespace AG.QC

open Space

variable {k : Type} [CommRing k] {X : Space k} {E : QC X} {A : CommAlgCat.{0} k} {n : ℕ}

lemma IsBundle.basis_away (h : E.IsBundle) (x : X A) (p : PrimeSpectrum A) :
    ∃ s, s ∉ p.asIdeal ∧ Nonempty (Module.Basis (Fin (Module.rankAtStalk (E.obj x) p))
      (AwayAlg s) (E.obj (X.map (toAway s) x))) := by
  obtain ⟨s, hs, ⟨b⟩⟩ := (h x).basis_away p
  exact ⟨s, hs, ⟨b.map (IsBC.fromTensor (E.isBC (toAway s) (x := x) rfl))⟩⟩

lemma HasRank.basis_away (h : E.HasRank n) (x : X A) (p : PrimeSpectrum A) :
    ∃ s, s ∉ p.asIdeal ∧ Nonempty (Module.Basis (Fin n)
      (AwayAlg s) (E.obj (X.map (toAway s) x))) := by
  rw [← (h x).rank p]
  exact h.isBundle.basis_away x p

variable [IsScheme X]

lemma IsBundle.exists_chart_basis (h : E.IsBundle) (t : X.Pt) :
    ∃ (R : _) (x : X R), IsChart x ∧ t ∈ Set.range (point x) ∧
      ∃ n, Nonempty (Module.Basis (Fin n) R (E.obj x)) := by
  obtain ⟨R,x,hx,p,rfl⟩ := IsScheme.exists_chart t
  obtain ⟨s,hs,hb⟩ := h.basis_away x p
  obtain ⟨q,hq⟩ := exists_primeMap_toAway hs
  exact ⟨_,_,hx.away s,⟨q, by rw [point_map, hq]⟩,_,hb⟩

lemma HasRank.exists_chart_basis (h : E.HasRank n) (t : X.Pt) :
    ∃ (R : _) (x : X R), IsChart x ∧ t ∈ Set.range (point x) ∧
      Nonempty (Module.Basis (Fin n) R (E.obj x)) := by
  obtain ⟨R,x,hx,p,rfl⟩ := IsScheme.exists_chart t
  obtain ⟨s,hs,hb⟩ := h.basis_away x p
  obtain ⟨q,hq⟩ := exists_primeMap_toAway hs
  exact ⟨_,_,hx.away s,⟨q, by rw [point_map, hq]⟩,hb⟩

end AG.QC
end OAI.NumberTheory.Langlands
