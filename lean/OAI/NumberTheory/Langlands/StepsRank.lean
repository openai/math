module

public import OAI.NumberTheory.Langlands.LatticeModifications.Projective

/-! # Rank after modification -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

lemma HasRank.of_injective {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] [Module S W] [IsScalarTower R S W]
    {f : V →ₗ[R] W} (hb : IsBaseChange S f)
    (hp : FiniteProjective R V) {n : ℕ} (hW : HasRank S W n)
    (hinj : Function.Injective (algebraMap R S)) : HasRank R V n := by
  have hdense : DenseRange (PrimeSpectrum.comap (algebraMap R S)) := by
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  refine ⟨hp, ?_⟩
  cases hp
  have := Module.finitePresentation_of_projective R V
  exact congrFun (hdense.equalizer Module.isLocallyConstant_rankAtStalk.continuous
    (continuous_const (y := n)) (funext fun p =>
      (Module.rankAtStalk_isBaseChange hb p).symm.trans (hW.rank p)))

namespace LatticeModifications

variable {R B : Type} [CommRing R] [CommRing B]
variable {V : Type} [AddCommGroup V] [Module R V]
variable {z : R} {π : R →+* B} {n r : ℕ} {L M : Submodule R V}


lemma IsModification.localized {W : Type} [AddCommGroup W] [Module R W]
    (h : IsModification z π r L M) {f : L →ₗ[R] W}
    (hf : IsLocalizedModule (Submonoid.powers z) f) :
    IsLocalizedModule (Submonoid.powers z) (f.comp (Submodule.inclusion h.le)) where
  map_units := hf.1
  surj := by
    intro w
    obtain ⟨⟨x, s⟩, hx⟩ := hf.2 w
    refine ⟨(⟨z • (x : V), h.smul_mem x.2⟩,
      (⟨z, Submonoid.mem_powers z⟩ : Submonoid.powers z) * s), ?_⟩
    change (z * (s : R)) • w = f (z • x)
    rw [mul_smul, show (s : R) • w = f x from hx, f.map_smul]
  exists_of_eq := by
    intro x y eq
    obtain ⟨s, hs⟩ := hf.3 eq
    exact ⟨s, Subtype.ext (congrArg (Subtype.val : L → V) hs)⟩

lemma IsModification.hasRank_right (h : IsModification z π r L M)
    (H : Leg z π) (hl : HasRank R L n) : HasRank R M n := by
  let S := Localization (Submonoid.powers z)
  let f := LocalizedModule.mkLinearMap (Submonoid.powers z) L
  have hf : IsLocalizedModule (Submonoid.powers z) f := inferInstance
  have hl' := hl.baseChange (isBC_toSL_iff.mpr
    (show IsBaseChange S f from (isLocalizedModule_iff_isBaseChange ..).mp hf))
  exact HasRank.of_injective ((isLocalizedModule_iff_isBaseChange ..).mp (h.localized hf))
    (h.finiteProjective H hl.toFiniteProjective) hl'
    (IsLocalization.injective S
      (Submonoid.powers_le.mpr (isRegular_iff_mem_nonZeroDivisors.mp H.regular)))

end LatticeModifications
end OAI.NumberTheory.Langlands
