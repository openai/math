module

public import OAI.NumberTheory.Langlands.LatticeModifications.StepsBasic

/-!
# Lattice comparison and rank

Equivalence with the definition via localization in §2.1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {R B : Type} [CommRing R] [CommRing B]
variable {V : Type} [AddCommGroup V] [Module R V]
variable {z : R} {π : R →+* B} {n r : ℕ} {L M : Submodule R V}

lemma subtype_localized_iff :
    IsLocalizedModule (Submonoid.powers z) L.subtype ↔
      Function.Bijective (fun x : V ↦ z • x) ∧ ∀ x : V, ∃ k : ℕ, z ^ k • x ∈ L := by
  constructor
  · intro h
    refine ⟨(Module.End.isUnit_iff _).mp
        (h.1 ⟨z, Submonoid.mem_powers z⟩), fun x ↦ ?_⟩
    obtain ⟨⟨y, _, k, rfl⟩, he⟩ := h.2 x
    change z ^ k • x = (y : V) at he
    exact ⟨k, he ▸ y.2⟩
  · rintro ⟨h, hs⟩
    refine ⟨?_, ?_, fun he ↦ ⟨1, by rw [L.injective_subtype he]⟩⟩
    · rintro ⟨_, k, rfl⟩
      simp only [map_pow]
      exact ((Module.End.isUnit_iff _).mpr h).pow k
    · intro x
      obtain ⟨k, hk⟩ := hs x
      exact ⟨(⟨_, hk⟩, ⟨_, k, rfl⟩), rfl⟩

lemma IsLattice.localized (h : IsLattice z n L) :
    IsLocalizedModule (Submonoid.powers z) L.subtype :=
  subtype_localized_iff.mpr ⟨h.invertible, h.spans⟩

section

variable (S : Type) [CommRing S] [Algebra R S] [IsLocalization (Submonoid.powers z) S]
    [Module S V] [IsScalarTower R S V]

lemma IsLattice.isBaseChange (h : IsLattice z n L) :
    IsBaseChange S L.subtype :=
  (isLocalizedModule_iff_isBaseChange ..).mp h.localized

lemma IsLattice.hasRank_ambient (h : IsLattice z n L) : HasRank S V n :=
  h.hasRank.baseChange (isBC_toSL_iff.mpr (h.isBaseChange S))

/-- Equivalence with the manuscript convention. Here `S` is the localization. -/
lemma isLattice_iff (hz : IsRegular z) (hV : HasRank S V n) :
    IsLattice z n L ↔ FiniteProjective R L ∧ IsBaseChange S L.subtype := by
  constructor
  · exact fun h ↦ ⟨h.hasRank.toFiniteProjective, h.isBaseChange S⟩
  rintro ⟨hp, hb⟩
  obtain ⟨hi, hs⟩ := (subtype_localized_iff (z := z)).mp
    ((isLocalizedModule_iff_isBaseChange ..).mpr hb)
  refine ⟨hi, ⟨hp, ?_⟩, hs⟩
  have hinj : Function.Injective (algebraMap R S) := IsLocalization.injective S
    (Submonoid.powers_le.mpr (isRegular_iff_mem_nonZeroDivisors.mp hz))
  have hdense : DenseRange (PrimeSpectrum.comap (algebraMap R S)) := by
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  cases hp
  have := Module.finitePresentation_of_projective R L
  exact congrFun (hdense.equalizer Module.isLocallyConstant_rankAtStalk.continuous
    (continuous_const (y := n)) (funext fun p ↦
      (Module.rankAtStalk_isBaseChange hb p).symm.trans (hV.rank p)))

end

lemma IsLattice.replace (h : IsLattice z n L) (hz : IsRegular z)
    (hp : FiniteProjective R M)
    (hs : ∀ x : V, ∃ k : ℕ, z ^ k • x ∈ M) : IsLattice z n M := by
  let S := Localization (Submonoid.powers z)
  have := h.localized
  let : Module S V := IsLocalizedModule.module (Submonoid.powers z) L.subtype
  have : IsScalarTower R S V :=
    IsLocalizedModule.isScalarTower_module (Submonoid.powers z) L.subtype
  exact (isLattice_iff S hz (h.hasRank_ambient S)).mpr
    ⟨hp, (isLocalizedModule_iff_isBaseChange ..).mp
      (subtype_localized_iff.mpr ⟨h.invertible, hs⟩)⟩

end OAI.NumberTheory.Langlands.LatticeModifications
