module

public import OAI.NumberTheory.Langlands.AdeleSplit
public import OAI.NumberTheory.Langlands.ContinuousMonoidHom.SplitEquiv
public import OAI.NumberTheory.Langlands.LocalFieldTime
import OAI.NumberTheory.Langlands.Place.ProductFormula
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import OAI.NumberTheory.Langlands.AdeleDiscrete

/-!
# Product formula, descent and splittings
-/

public section

noncomputable section

open Filter Topology NumberField OAI.NumberTheory.Langlands.NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

variable {K : Type} [Field K] [NumberField K]

theorem localTime_eq {F : Type} [NontriviallyNormedField F] [LocalFld F] (x : Fˣ) :
    localTime F x = negLogEquiv (modulusUnits _ x) := rfl

namespace Idele

@[simp] theorem modulus_principal (x : Kˣ) : modulus K (principal K x) = 1 := by
  apply Units.ext
  rw [modulus_val]
  simp only [principal_apply_val, Units.val_one]
  rw [tprod_eq_finprod (Place.eventually_modulus_eq_one x.ne_zero), Place.product_formula x.ne_zero]

@[simp] theorem time_principal (x : Kˣ) : time K (principal K x) = 1 := by
  rw [time_apply, modulus_principal, map_one]

@[simp] theorem time_single (v : Place K) (x : v.Compˣ) :
    time K (single v x) = localTime _ x := by
  rw [time_apply, modulus_single, localTime_eq]

theorem eventually_localTime (x : Idele K) : ∀ᶠ v in cofinite, localTime _ (x v) = 1 := by
  filter_upwards [x.eventually_modulusUnits] with v h
  rw [localTime_eq, h, map_one]

theorem hasProd_time (x : Idele K) :
    HasProd (fun v => localTime _ (x v)) (time K x) :=
  (hasProd_modulus x).map negLogEquiv negLogEquiv.continuous

theorem hasSum_time (x : Idele K) :
    HasSum (fun v => (localTime _ (x v)).toAdd) (time K x).toAdd := by
  exact hasProd_time x

theorem time_toAdd (x : Idele K) :
    (time K x).toAdd = ∑' v, (localTime _ (x v)).toAdd :=
  (hasSum_time x).tsum_eq.symm

variable (K)

theorem archDegree_eq : archDegree K = Module.finrank ℚ K := by
  simp only [archDegree, InfinitePlace.absDegree_comp, InfinitePlace.sum_mult_eq]

@[simp] theorem modulus_archScalar (x : ℝ≥0ˣ) :
    modulus K (archScalar K x) = x ^ Module.finrank ℚ K := by
  rw [modulus_archScalar', archDegree_eq]

theorem split_apply (x : ℝ≥0ˣ) :
    split K x = archScalar K (rpowHom (Module.finrank ℚ K : ℝ)⁻¹ x) := by
  rw [split_apply', archDegree_eq]

theorem archScalar_eq_split (x : ℝ≥0ˣ) :
    archScalar K x = split K (x ^ Module.finrank ℚ K) := by
  rw [split_apply]
  congr 1
  apply Units.ext
  rw [rpowHom_val, Units.val_pow_eq_pow_val,
    NNReal.pow_rpow_inv_natCast _ Module.finrank_pos.ne']

/-- Product decomposition. -/
def splitEquiv : modOne K × ℝ≥0ˣ ≃ₜ* Idele K :=
  ContinuousMonoidHom.splitEquiv _ _ (modulus_split K) (fun _ _ _ => Commute.all _ _)

theorem splitEquiv_apply (x) :
    splitEquiv K x = x.1.val * split K x.2 := by rfl

theorem splitEquiv_symm_fst (x) :
    ((splitEquiv K).symm x).1.val = x / split K (modulus K x) := by rfl

@[simp] theorem splitEquiv_symm_snd (x) :
    ((splitEquiv K).symm x).2 = modulus K x := by rfl

@[simp] theorem modulus_splitEquiv (x) :
    modulus K (splitEquiv K x) = x.2 :=
  ContinuousMonoidHom.apply_splitEquiv ..

theorem isOpenQuotientMap_modulus : IsOpenQuotientMap (modulus K) :=
  isOpenQuotientMap_snd.comp (splitEquiv K).symm.toHomeomorph.isOpenQuotientMap

theorem isOpenQuotientMap_time : IsOpenQuotientMap (time K) :=
  negLogEquiv.toHomeomorph.isOpenQuotientMap.comp (isOpenQuotientMap_modulus K)

theorem isClosedEmbedding_split : IsClosedEmbedding (split K) :=
  Function.LeftInverse.isClosedEmbedding (modulus_split K) (modulus K).continuous
    (split K).continuous

theorem isClosedEmbedding_sectionTime : IsClosedEmbedding (sectionTime K) :=
  (isClosedEmbedding_split K).comp negLogEquiv.symm.toHomeomorph.isClosedEmbedding

end Idele

namespace IdeleClass

@[simp] theorem modulus_mk (x : Idele K) : modulus K (mk K x) = Idele.modulus K x := by
  rw [modulus_eq_lift K Idele.modulus_principal, lift_mk]

@[simp] theorem time_mk (x : Idele K) : time K (mk K x) = Idele.time K x := by
  rw [time_apply, modulus_mk, Idele.time_apply]

@[simp] theorem mk_mem_modOne (x : Idele K) : mk K x ∈ modOne K ↔ x ∈ Idele.modOne K := by
  rw [mem_modOne, modulus_mk, Idele.mem_modOne]

@[simp] theorem modulus_single (v : Place K) (x : v.Compˣ) :
    modulus K (single v x) = modulusUnits _ x := by
  rw [← mk_single, modulus_mk, Idele.modulus_single]

@[simp] theorem time_single (v : Place K) (x : v.Compˣ) :
    time K (single v x) = localTime _ x := by
  rw [← mk_single, time_mk, Idele.time_single]

variable (K)

@[simp] theorem modulus_archScalar (x : ℝ≥0ˣ) :
    modulus K (archScalar K x) = x ^ Module.finrank ℚ K := by
  rw [← mk_archScalar, modulus_mk, Idele.modulus_archScalar]

theorem split_apply (x : ℝ≥0ˣ) :
    split K x = archScalar K (rpowHom (Module.finrank ℚ K : ℝ)⁻¹ x) := by
  rw [← mk_split, Idele.split_apply, mk_archScalar]

theorem archScalar_eq_split (x : ℝ≥0ˣ) :
    archScalar K x = split K (x ^ Module.finrank ℚ K) := by
  rw [← mk_archScalar, Idele.archScalar_eq_split, mk_split]

@[simp] theorem modulus_split (x : ℝ≥0ˣ) : modulus K (split K x) = x := by
  rw [← mk_split, modulus_mk, Idele.modulus_split]

@[simp] theorem modulus_sectionTime (t : Multiplicative ℝ) :
    modulus K (sectionTime K t) = negLogEquiv.symm t := by
  rw [sectionTime_apply, modulus_split]

@[simp] theorem time_sectionTime (t : Multiplicative ℝ) :
    time K (sectionTime K t) = t := by
  rw [time_apply, modulus_sectionTime, negLogEquiv.apply_symm_apply]

/-- Product decomposition. -/
def splitEquiv : modOne K × ℝ≥0ˣ ≃ₜ* IdeleClass K :=
  ContinuousMonoidHom.splitEquiv _ _ (modulus_split K) (fun _ _ _ => Commute.all _ _)

theorem splitEquiv_apply (x) :
    splitEquiv K x = x.1.val * split K x.2 := by rfl

theorem splitEquiv_symm_fst (x) :
    ((splitEquiv K).symm x).1.val = x / split K (modulus K x) := by rfl

@[simp] theorem splitEquiv_symm_snd (x) :
    ((splitEquiv K).symm x).2 = modulus K x := by rfl

@[simp] theorem modulus_splitEquiv (x) :
    modulus K (splitEquiv K x) = x.2 :=
  ContinuousMonoidHom.apply_splitEquiv ..

theorem isOpenQuotientMap_modulus : IsOpenQuotientMap (modulus K) :=
  isOpenQuotientMap_snd.comp (splitEquiv K).symm.toHomeomorph.isOpenQuotientMap

theorem isOpenQuotientMap_time : IsOpenQuotientMap (time K) :=
  negLogEquiv.toHomeomorph.isOpenQuotientMap.comp (isOpenQuotientMap_modulus K)

theorem isClosedEmbedding_split : IsClosedEmbedding (split K) :=
  Function.LeftInverse.isClosedEmbedding (modulus_split K) (modulus K).continuous
    (split K).continuous

theorem isClosedEmbedding_sectionTime : IsClosedEmbedding (sectionTime K) :=
  (isClosedEmbedding_split K).comp negLogEquiv.symm.toHomeomorph.isClosedEmbedding

/-- Quotient map from module-one ideles. -/
def mkModOne : Idele.modOne K →ₜ* modOne K where
  toFun x := ⟨mk K x.val, (mk_mem_modOne _).mpr x.property⟩
  map_one' := Subtype.ext (map_one (mk K))
  map_mul' _ _ := Subtype.ext (map_mul (mk K) _ _)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (mk K).continuous.comp continuous_subtype_val

@[simp] theorem mkModOne_val (x : Idele.modOne K) :
    (mkModOne K x).val = mk K x.val := by rfl

theorem isOpenQuotientMap_mkModOne : IsOpenQuotientMap (mkModOne K) :=
  ((isOpenQuotientMap_mk K).restrictPreimage (modOne K)).comp
    (Homeomorph.subtype (Homeomorph.refl _) (fun _ => (mk_mem_modOne _).symm)).isOpenQuotientMap

end IdeleClass

end OAI.NumberTheory.Langlands
