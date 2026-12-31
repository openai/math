module

public import OAI.NumberTheory.Langlands.PlacesRestrict

/-!
# Action on places; decomposition groups
-/

@[expose] public section

noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands
variable {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L]

namespace Place

variable (σ : Gal(L/K)) (w : Place L)

instance : MulAction Gal(L/K) (Place L) where
  smul g v := v.restrict g.symm.toRingHom
  one_smul v := v.restrict_id
  mul_smul g h v := v.restrict_comp h.symm.toRingHom g.symm.toRingHom

lemma smul_def : σ • w = w.restrict σ.symm.toRingHom := rfl

lemma restrict_aut : w.restrict σ.toRingHom = σ⁻¹ • w := rfl

lemma abv_smul (x : L) : (σ • w).abv x = w.abv (σ.symm x) := w.abv_restrict σ.symm.toRingHom x

lemma restrict_smul [NumberField K] :
    (σ • w).restrict (algebraMap K L) = w.restrict (algebraMap K L) := by
  rw [smul_def, ← restrict_comp]
  exact congrArg w.restrict σ.symm.toAlgHom.comp_algebraMap

variable (K) in
/-- Decomposition subgroup. -/
def decomp : Subgroup Gal(L/K) :=
  MulAction.stabilizer _ w

lemma mem_decomp : σ ∈ w.decomp K ↔ σ • w = w :=
  Iff.rfl

lemma mem_decomp_iff : σ ∈ w.decomp K ↔ w.restrict σ.toRingHom = w := by
  rw [restrict_aut, ← mem_decomp, Subgroup.inv_mem_iff]

end Place

open scoped Pointwise

namespace FinPlace

variable (σ : Gal(L/K)) (w : FinPlace L)

instance : MulAction Gal(L/K) (FinPlace L) where
  smul g v := v.restrict g.symm.toRingHom
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma smul_def : σ • w = w.restrict σ.symm.toRingHom := rfl

lemma restrict_smul [NumberField K] :
    (σ • w).restrict (algebraMap K L) = w.restrict (algebraMap K L) :=
  Place.finite.inj (w.toPlace.restrict_smul σ)

lemma asIdeal_smul : (σ • w).asIdeal = σ • w.asIdeal := by
  rw [Ideal.pointwise_smul_eq_comap]
  rfl

variable (K) in
/-- Decomposition subgroup. -/
abbrev decomp : Subgroup Gal(L/K) := w.toPlace.decomp K

lemma mem_decomp : σ ∈ w.decomp K ↔ σ • w = w :=
  Place.finite_inj (v := σ • w)

lemma decomp_eq : w.decomp K = MulAction.stabilizer _ w.asIdeal := by
  ext σ
  rw [MulAction.mem_stabilizer_iff, ← asIdeal_smul, mem_decomp]
  exact IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.eq_iff.symm

end FinPlace

namespace Place

lemma smul_finite (σ : Gal(L/K)) (w : FinPlace L) :
    σ • finite w = finite (σ • w) := rfl

lemma smul_infinite (σ : Gal(L/K)) (w : InfinitePlace L) :
    σ • infinite w = infinite (σ • w) := rfl

end Place

end OAI.NumberTheory.Langlands
