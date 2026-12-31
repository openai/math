module

public import OAI.NumberTheory.Langlands.FinitePlace
public import OAI.NumberTheory.Langlands.AdeleSplit
public import OAI.NumberTheory.Langlands.AdeleMeasurableSpace

/-!
# The compact quotient B_F^0 of idele classes

See P1 `uni:net`, `sensors:picard`. We write the group multiplicatively.
-/

@[expose] public section

noncomputable section

open NumberField TopologicalSpace
open scoped NNReal

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Field K] [NumberField K]

/-- Kernel of projection to B_F^0. -/
def IdeleClass.picKernel : Subgroup (IdeleClass K) :=
  IdeleClass.finiteUnits K ⊔ (IdeleClass.archScalar K).range

/-- Idele classes modulo finite integral units and positive archimedean diagonal. -/
def PicZero := IdeleClass K ⧸ IdeleClass.picKernel K
deriving CommGroup, TopologicalSpace, MeasurableSpace, IsTopologicalGroup,
  SecondCountableTopology

namespace PicZero

/-- Projection. -/
def mk : IdeleClass K →ₜ* PicZero K where
  __ := QuotientGroup.mk' _
  continuous_toFun := QuotientGroup.continuous_mk

theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk K) :=
  QuotientGroup.isOpenQuotientMap_mk

theorem mk_surjective : Function.Surjective (mk K) :=
  (isOpenQuotientMap_mk K).surjective

variable {K}

theorem mk_eq_one (x : IdeleClass K) :
    mk K x = 1 ↔ x ∈ IdeleClass.picKernel K :=
  QuotientGroup.eq_one_iff _

theorem mk_eq_one_of_mem_finiteUnits {x : IdeleClass K} (h : x ∈ IdeleClass.finiteUnits K) :
    mk K x = 1 :=
  (mk_eq_one _).mpr ((show IdeleClass.finiteUnits K ≤ IdeleClass.picKernel K from le_sup_left) h)

@[simp] theorem mk_archScalar (x : ℝ≥0ˣ) : mk K (IdeleClass.archScalar K x) = 1 :=
  (mk_eq_one _).mpr
    ((show (IdeleClass.archScalar K).range ≤ IdeleClass.picKernel K from le_sup_right) ⟨_, rfl⟩)

@[simp] theorem mk_split (x : ℝ≥0ˣ) : mk K (IdeleClass.split K x) = 1 := by
  rw [← IdeleClass.mk_split, Idele.split_apply', IdeleClass.mk_archScalar, mk_archScalar]

@[simp] theorem mk_sectionTime (t : Multiplicative ℝ) :
    mk K (IdeleClass.sectionTime K t) = 1 := by
  rw [IdeleClass.sectionTime_apply, mk_split]

/-- Class of a uniformizer. -/
def prime (v : FinPlace K) : PicZero K :=
  mk K (IdeleClass.single v.toPlace (uniformizer _))

theorem mk_single_finite (v : FinPlace K) (x : v.Compˣ) :
    mk K (IdeleClass.single v.toPlace x) = prime v ^ ordInt x.val := by
  rw [prime, ← div_eq_one, ← map_zpow, ← map_zpow, ← map_div, ← map_div]
  apply mk_eq_one_of_mem_finiteUnits
  rw [← IdeleClass.mk_single]
  refine ⟨_, ?_, rfl⟩
  rw [SetLike.mem_coe, Idele.single_mem_finiteUnits, v.mem_ringUnits_iff_ordHom, map_div, map_zpow]
  apply Multiplicative.toAdd.injective
  simp [ordHom_apply]

theorem mk_single_uniformizer (v : FinPlace K) (x : v.Compˣ) (h : IsUnif x.val) :
    mk K (IdeleClass.single v.toPlace x) = prime v := by
  rw [mk_single_finite, h.ordInt_eq, zpow_one]

variable {M : Type*} [Monoid M] [TopologicalSpace M]

/-- Descent to B_F^0. -/
def lift (f : IdeleClass K →ₜ* M) (h : IdeleClass.picKernel K ≤ f.ker) :
    PicZero K →ₜ* M where
  __ := QuotientGroup.lift _ f.toMonoidHom h
  continuous_toFun := (isOpenQuotientMap_mk K).isQuotientMap.continuous_iff.mpr f.continuous

@[simp] theorem lift_mk (f : IdeleClass K →ₜ* M) (h : IdeleClass.picKernel K ≤ f.ker)
    (x : IdeleClass K) : lift f h (mk K x) = f x := rfl

end PicZero

end OAI.NumberTheory.Langlands
