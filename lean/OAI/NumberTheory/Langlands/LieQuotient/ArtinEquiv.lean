module

public import OAI.NumberTheory.Langlands.MotionArtin

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LieQuotient

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]

lemma toArtin_bijective (F : GField) :
    Function.Bijective (toArtin (le_refl (artin K F))) := by
  refine ⟨?_, toArtin_surjective _⟩
  rw [injective_iff_map_eq_one]
  intro g
  obtain ⟨x, rfl⟩ := (artin K F).proj_surjective g
  simp [proj_eq_one]

/-- The Artin quotient is the finite Galois group. -/
@[expose] def artinEquiv (F : GField) : (artin K F).G ≃ₜ* F.G :=
  ⟨MulEquiv.ofBijective _ (toArtin_bijective K F),
    map_continuous (toArtin _), continuous_of_discreteTopology⟩

lemma artinEquiv_apply (F : GField) (x : (artin K F).G) :
    artinEquiv K F x = toArtin le_rfl x := rfl

@[simp] lemma artinEquiv_proj (F : GField) (x : K) :
    artinEquiv K F ((artin K F).proj x) = GalCompact.artin K F x :=
  toArtin_proj le_rfl x

instance (F : GField) : Finite (artin K F).G :=
  Finite.of_equiv _ (artinEquiv K F).symm.toEquiv

end OAI.NumberTheory.Langlands.LieQuotient
