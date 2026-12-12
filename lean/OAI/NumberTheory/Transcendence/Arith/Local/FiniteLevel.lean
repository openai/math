module

public import OAI.NumberTheory.Transcendence.Arith.Local.FiniteLevelSpec
import OAI.NumberTheory.Transcendence.Arith.Local.Coverage
import OAI.NumberTheory.Transcendence.Arith.CFT.FieldLocal
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

/-!
# Finite Galois extensions: places and Frobenius

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith
open Local NumberField
open scoped Pointwise

section
variable (K : Type*) {L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] (w : FinPlace L)

omit [IsGalois K L] [NumberField K] in
private lemma stab_asIdeal :
    MulAction.stabilizer Gal(L/K) w.asIdeal =
      MulAction.stabilizer Gal(L/K) w.place := by
  ext g
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← FinPlace.asIdeal_smul,
    FinPlace.place, Place.smul_fin, Place.fin.injEq]
  exact ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext h, fun h => by rw [h]⟩

private lemma card_inertia :
    Nat.card (w.asIdeal.inertia Gal(L/K)) = w.relE (algebraMap K L) := by
  let v := w.comap (algebraMap K L)
  have hv : w.asIdeal.LiesOver v.asIdeal := FinPlace.liesOver_iff.mpr rfl
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(L/K)]
  exact rfl
end


variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (h : K ≤ L) [(GKrel K L).Normal]
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

private lemma incl_le (x : 𝓞 L) :
    ‖ι (inclAlg L (x:L))‖ ≤ 1 :=
  (PlaceIdentification.norm (placeIdentification L ι) (x:L)) ▸ (finPlace L ι).abv_le_one x

theorem map_restrictRel_inertiaAt :
    letI := incAlg h
    (inertiaAt K ι).map (restrictRel h) = (finPlace L ι).asIdeal.inertia Gal(L/K) := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨σ,hσ,rfl⟩ x
    change _ ∈ (finPlace L ι).asIdeal
    rw [← FinPlace.abv_lt_one_iff, abv_finPlace]
    change ‖ι (inclAlg L (restrictRel h σ x - x))‖ < 1
    rw [map_sub (inclAlg L), inclAlg_restrictRel]
    exact (((placeIdentification K ι).inertia σ).mp hσ).2 _ (incl_le ι x)
  · rw [card_map_restrictRel_inertiaAt, card_inertia]; exact le_rfl

theorem isArithFrobAt_restrictRel (σ : GK K) (hσ : IsGeoFrobK K ι σ⁻¹) :
    letI := incAlg h
    letI : IsGalois K L := galoisRel h
    IsArithFrobAt (𝓞 K) (restrictRel h σ) (finPlace L ι).asIdeal := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  intro x
  have id := placeIdentification K ι
  have e : resCard K ι = Nat.card (𝓞 K ⧸ (finPlace L ι).asIdeal.under (𝓞 K)) := by
    rw [id.residue.1, ← comap_finPlace ι h]; rfl
  rw [← e, ← FinPlace.abv_lt_one_iff, abv_finPlace]
  change ‖ι (inclAlg L (restrictRel h σ x - (x:L) ^ resCard K ι))‖ < 1
  have hx := ((id.frobenius _).mp hσ).2 _ (incl_le ι (restrictRel h σ • x))
  change ‖ι ((σ : GQ)⁻¹ (inclAlg L (restrictRel h σ x)) ^ _ -
    inclAlg L (restrictRel h σ x))‖ < 1 at hx
  rw [inclAlg_restrictRel, show ∀ x, (σ:GQ)⁻¹ ((σ:GQ) x) = x from (σ:GQ).symm_apply_apply] at hx
  rw [← neg_sub, map_neg, map_neg, norm_neg, map_sub (inclAlg L), map_pow, inclAlg_restrictRel]
  exact hx

theorem finiteLevelAt : FiniteLevelAt h ι := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  constructor
  · exact (map_restrictRel_decompAt h ι).trans (stab_asIdeal _ _).symm
  · exact map_restrictRel_inertiaAt h ι
  · intro g
    constructor
    · rintro ⟨σ,hσ,rfl⟩
      exact isArithFrobAt_restrictRel h ι σ hσ
    · intro hg
      let σ := arithFrobAt K ι
      have id := placeIdentification K ι
      have hσ : IsGeoFrobK K ι σ⁻¹ := id.exists_frobenius
      have he := IsArithFrobAt.mul_inv_mem_inertia hg (isArithFrobAt_restrictRel h ι σ hσ)
      rw [← map_restrictRel_inertiaAt h ι] at he
      obtain ⟨τ,hτ,e⟩ := he
      refine ⟨τ * σ, (id.frobenius_coset _ hσ _).mpr ?_, ?_⟩
      · simpa using (inertiaAt K ι).inv_mem hτ
      · rw [map_mul, e, inv_mul_cancel_right]

theorem finiteLevel : FiniteLevel where
  relative h :=
    ⟨normal_GKrel_iff h, fun [_] =>
      ⟨restrictRel_surjective h, inclAlg_restrictRel h, finiteLevelAt h⟩⟩
  rational E _ _ _ _ ι := by
    have h : ⊥ ≤ E := bot_le
    let := incAlg h
    have : (GKrel ⊥ E).Normal :=
      (normal_GKrel_iff h).mpr (IsGalois.tower_top_of_isGalois ℚ _ _)
    have he (σ : GK ⊥) : restrictK E σ = (restrictRel h σ).restrictScalars ℚ := by
      ext x
      exact (coe_restrictK E σ x).trans (coe_restrictRel h σ x).symm
    ext g
    obtain ⟨σ,rfl⟩ := restrictK_surjective E g
    lift σ to GK ⊥ using (by rw [GK_bot]; trivial)
    rw [he σ]
    have e : restrictRel h σ ∈ (decompAt ⊥ ι).map (restrictRel h) ↔
        (restrictRel h σ).restrictScalars ℚ ∈
          MulAction.stabilizer Gal(E/ℚ) (finPlace E ι).asIdeal := by
      rw [(finiteLevelAt h ι).decomp]
      rfl
    rw [← e]
    simp only [Subgroup.mem_map, MonoidHom.comp_apply, Subgroup.coe_subtype, he,
      (AlgEquiv.restrictScalars_injective ℚ).eq_iff]

end Arith

end OAI.NumberTheory.Transcendence
