module

public import OAI.NumberTheory.Langlands.PicardQuotient
public import OAI.NumberTheory.Langlands.AdeleMixed
public import OAI.NumberTheory.Langlands.FractionalIdealOfIdele
import OAI.NumberTheory.Langlands.LocalFieldModulus
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# The Picard map in mixed coordinates
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

open scoped nonZeroDivisors
open mixedEmbedding

local notation "FI" => (FractionalIdeal (𝓞 K)⁰ K)ˣ

variable (K)

namespace Idele

/-- Ideal and archimedean components of an idele. -/
def pair : Idele K →* FI × (mixedSpace K)ˣ :=
  (ideal K).prod (((ArchIdele.mixed K).toMulEquiv.toMonoidHom).comp
    (archPart K).toMonoidHom)

theorem pair_apply (x : Idele K) :
    pair K x = (ideal K x, ArchIdele.mixed K (archPart K x)) := by rfl

theorem pair_eq_one (x : Idele K) : pair K x = 1 ↔ x ∈ finiteUnits K := by
  rw [pair_apply, Prod.ext_iff]
  change (ideal K x = 1 ∧ ArchIdele.mixed K _ = 1) ↔ _
  rw [← map_one (ArchIdele.mixed K), (ArchIdele.mixed K).injective.eq_iff,
    ideal_eq_one, mem_level_empty, mem_finiteUnits]
  simp only [funext_iff, archPart_apply, Pi.one_apply]

@[simp] theorem pair_principal (a : Kˣ) :
    pair K (principal K a) =
      (toPrincipalIdeal (𝓞 K) K a, Units.map (mixedEmbedding K).toMonoidHom a) := by
  rw [pair_apply, ideal_principal]
  exact Prod.ext rfl (Units.ext (ArchIdele.mixed_principal ..))

@[simp] theorem pair_ofFinite (x : FiniteIdele K) :
    pair K (ofFinite K x) = (FiniteIdele.ideal K x, 1) := by simp [pair_apply]

@[simp] theorem pair_ofArch (x : ArchIdele K) :
    pair K (ofArch K x) = (1, ArchIdele.mixed K x) := by simp [pair_apply]

theorem pair_surjective : Function.Surjective (pair K) := by
  rintro ⟨I, z⟩
  exact ⟨ofFinite K (FiniteIdele.idealLift K I) * ofArch K ((ArchIdele.mixed K).symm z),
    by simp⟩

variable {K} in
theorem pair_single (v : FinPlace K) (x : v.Compˣ) :
    pair K (single v.toPlace x) = (v.asFractionalIdeal ^ ordInt x.val, 1) := by
  rw [pair_apply, ideal_single]
  have : archPart K (single v.toPlace x) = 1 := by
    funext w
    rw [archPart_apply, single_of_ne (by intro h; cases h)]
    rfl
  rw [this, map_one]

theorem ofArch_archScalar (t : ℝ≥0ˣ) :
    ofArch K (archPart K (archScalar K t)) = archScalar K t := by
  apply DFunLike.ext
  rintro (v|v) <;> simp

theorem archScalar_mixed (t : ℝ≥0ˣ) :
    (ArchIdele.mixed K (archPart K (archScalar K t))).val =
      algebraMap ℝ _ t := by
  rw [ArchIdele.mixed_val, ← AlgHomClass.commutes (ArchAdele.mixed K)]
  congr 1
  funext v
  simp

end Idele

namespace PicZero

open Analysis.Langlands

/-- Map a fractional ideal and archimedean vector to their time and Picard coordinates. -/
def pair : FI × (mixedSpace K)ˣ →* Multiplicative ℝ × PicZero K :=
  (Idele.pair K).liftOfSurjective (Idele.pair_surjective K)
    ⟨(jointIdele K).toMonoidHom, fun _ h =>
      jointIdele_eq_one_of_mem K ((Idele.pair_eq_one ..).mp h)⟩

theorem pair_idele (x : Idele K) : pair K (Idele.pair K x) = jointIdele K x := by
  rw [pair, MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply]
  rfl

theorem pair_surjective : Function.Surjective (pair K) := by
  intro y
  obtain ⟨x, rfl⟩ := (isOpenQuotientMap_jointIdele K).surjective y
  exact ⟨_, pair_idele K x⟩

theorem pair_eq_one (x : FI × (mixedSpace K)ˣ) : pair K x = 1 ↔
    ∃ a : Kˣ, (toPrincipalIdeal (𝓞 K) K a,
      Units.map (mixedEmbedding K).toMonoidHom a) = x := by
  obtain ⟨x, rfl⟩ := Idele.pair_surjective K x
  simp only [pair_idele, jointIdele_eq_one, ← Idele.pair_eq_one, map_div,
    div_eq_one, Idele.pair_principal]
  exact exists_congr fun _ => eq_comm

theorem pair_eq_one' (I : FI) (z : (mixedSpace K)ˣ) : pair K (I, z) = 1 ↔
    ∃ a : Kˣ, toPrincipalIdeal (𝓞 K) K a = I ∧ mixedEmbedding K a = z.val := by
  rw [pair_eq_one]
  refine exists_congr fun a => ?_
  exact Prod.mk.injEq .. |>.to_iff.trans (and_congr_right (fun _ => Units.ext_iff))

theorem pair_arch (z : (mixedSpace K)ˣ) :
    pair K (1, z) = jointArch K ((ArchIdele.mixed K).symm z) := by
  simpa [jointArch] using pair_idele K (Idele.ofArch K ((ArchIdele.mixed K).symm z))

theorem continuous_pair_arch : Continuous (fun z => pair K (1, z)) := by
  simp only [pair_arch]
  exact (jointArch K).continuous.comp (ArchIdele.mixed K).symm.continuous

theorem isOpenMap_pair_arch : IsOpenMap (fun z => pair K (1, z)) := by
  simp only [pair_arch]
  exact (isOpenMap_jointArch K).comp (ArchIdele.mixed K).symm.toHomeomorph.isOpenMap

theorem pair_scalar (z : (mixedSpace K)ˣ) (t : ℝ) (ht : 0 < t)
    (hz : z.val = algebraMap ℝ _ t) :
    pair K (1, z) =
    (Multiplicative.ofAdd (-(Module.finrank ℚ K * Real.log t)), 1) := by
  let u : ℝ≥0ˣ := Units.mk0 ⟨t, ht.le⟩ ((show 0 < (⟨t, _⟩ : ℝ≥0) from ht).ne')
  have hu : (u : ℝ) = t := rfl
  have : ArchIdele.mixed K (Idele.archPart K (Idele.archScalar K u)) = z :=
    Units.ext ((Idele.archScalar_mixed K u).trans hz.symm)
  rw [← this, ← Idele.pair_ofArch, Idele.ofArch_archScalar, pair_idele, jointIdele_apply]
  simp [Idele.time_apply, negLogEquiv_apply, Real.log_pow, hu]

variable {K}

theorem pair_prime (v : FinPlace K) :
    pair K (v.asFractionalIdeal, 1) =
      (Multiplicative.ofAdd (Real.log v.q), prime v) := by
  have h := pair_idele K (Idele.single v.toPlace (uniformizer _))
  rw [Idele.pair_single, ordInt_uniformizer, zpow_one, jointIdele_apply,
    IdeleClass.mk_single, Idele.time_single] at h
  rw [h]
  refine Prod.ext (Multiplicative.toAdd.injective ?_) rfl
  simp only [localTime_apply, coe_modulus_uniformizer, v.resCard_comp, Real.log_inv,
    neg_neg, toAdd_ofAdd]

end PicZero
end OAI.NumberTheory.Langlands
