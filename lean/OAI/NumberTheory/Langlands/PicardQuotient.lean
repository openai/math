module

public import OAI.NumberTheory.Langlands.PicZero
public import OAI.NumberTheory.Langlands.NormOneIdeleClassCompactness
public import OAI.NumberTheory.Langlands.ClassBorel
public import OAI.NumberTheory.Langlands.AdeleDecomposition
import OAI.NumberTheory.Langlands.FractionalIdealOfIdele

/-!
# Compact zero-component Picard quotient, joint time projection and archimedean chart
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

variable (K)

namespace IdeleClass

theorem finiteUnits_le_modOne : finiteUnits K ≤ modOne K := by
  rintro _ ⟨x, hx, rfl⟩
  exact (mk_mem_modOne _).mpr (Idele.finiteUnits_le_modOne K hx)

theorem picKernel_eq : picKernel K = finiteUnits K ⊔ (split K).range := by
  have e : (archScalar K).range = (split K).range := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, (archScalar_eq_split K x).symm⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, (split_apply K x).symm⟩
  rw [picKernel, e]

open scoped Pointwise in
theorem isClosed_picKernel : IsClosed (picKernel K : Set (IdeleClass K)) := by
  have e : (picKernel K : Set (IdeleClass K)) = (finiteUnits K : Set (IdeleClass K)) *
      Set.range (split K) := by
    ext x
    rw [picKernel_eq, SetLike.mem_coe, Subgroup.mem_sup]
    rfl
  rw [e]
  exact (isClosedEmbedding_split K).isClosed_range.mul_left_of_isCompact (isCompact_finiteUnits K)

end IdeleClass

namespace PicZero

instance : T2Space (PicZero K) := by
  have : IsClosed (IdeleClass.picKernel K : Set (IdeleClass K)) :=
    IdeleClass.isClosed_picKernel K
  exact (inferInstance : T2Space (IdeleClass K ⧸ IdeleClass.picKernel K))

instance : BorelSpace (PicZero K) := by
  have : IsClosed (IdeleClass.picKernel K : Set (IdeleClass K)) :=
    IdeleClass.isClosed_picKernel K
  have : PolishSpace (IdeleClass K) := polishSpace_group _
  exact QuotientGroup.borelSpace (N := IdeleClass.picKernel K)

/-- Joint projection. -/
@[expose] def joint : IdeleClass K →ₜ* Multiplicative ℝ × PicZero K :=
  (IdeleClass.time K).prod (mk K)

theorem joint_apply (x : IdeleClass K) : joint K x = (IdeleClass.time K x, mk K x) := rfl

theorem isOpenQuotientMap_joint : IsOpenQuotientMap (joint K) := by
  let f (y : Multiplicative ℝ × IdeleClass K) :=
    y.2 * IdeleClass.sectionTime K (y.1 / IdeleClass.time K y.2)
  refine IsOpenQuotientMap.of_comp (show Continuous f from by unfold f; fun_prop)
    (fun x => ⟨(IdeleClass.time K x, x), by simp [f]⟩) (joint K).continuous ?_
  have : joint K ∘ f = Prod.map id (mk K) := by ext <;> simp [f, joint_apply]
  rw [this]
  exact IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_mk K)

theorem joint_eq_one (x : IdeleClass K) :
    joint K x = 1 ↔ x ∈ IdeleClass.finiteUnits K := by
  rw [joint_apply, Prod.ext_iff]
  change (IdeleClass.time K x = 1 ∧ mk K x = 1) ↔ _
  rw [← IdeleClass.mem_modOne_iff_time]
  constructor
  · rw [mk_eq_one, IdeleClass.picKernel_eq, Subgroup.mem_sup]
    rintro ⟨h, y, hy, _, ⟨z, rfl⟩, rfl⟩
    have hy' := (IdeleClass.mem_modOne ..).mp (IdeleClass.finiteUnits_le_modOne K hy)
    rw [IdeleClass.mem_modOne, map_mul, hy', one_mul] at h
    have hz := (IdeleClass.modulus_split K z).symm.trans h
    simpa [hz]
  · exact fun h => ⟨IdeleClass.finiteUnits_le_modOne K h, mk_eq_one_of_mem_finiteUnits h⟩

theorem mk_modOne_surjective (x : PicZero K) :
    ∃ y ∈ IdeleClass.modOne K, mk K y = x := by
  obtain ⟨y, hy⟩ := (isOpenQuotientMap_joint K).surjective (1, x)
  rw [joint_apply, Prod.mk.injEq, ← IdeleClass.mem_modOne_iff_time] at hy
  exact ⟨y, hy⟩

instance : CompactSpace (PicZero K) := by
  have e : mk K '' (IdeleClass.modOne K) = Set.univ :=
    Set.eq_univ_of_forall (mk_modOne_surjective K)
  exact ⟨e ▸ (IdeleClass.isCompact_modOne K).image (mk K).continuous⟩

/-- Joint projection on ideles. -/
@[expose] def jointIdele : Idele K →ₜ* Multiplicative ℝ × PicZero K :=
  (joint K).comp (IdeleClass.mk K)

theorem jointIdele_apply (x : Idele K) : jointIdele K x =
    (Idele.time K x, mk K (IdeleClass.mk K x)) := by
  simp [jointIdele, joint_apply]

theorem isOpenQuotientMap_jointIdele : IsOpenQuotientMap (jointIdele K) :=
  (isOpenQuotientMap_joint K).comp (IdeleClass.isOpenQuotientMap_mk K)

@[simp] theorem jointIdele_principal (x : Kˣ) :
    jointIdele K (Idele.principal K x) = 1 := by
  simp [jointIdele]

theorem jointIdele_eq_one_of_mem {x : Idele K} (h : x ∈ Idele.finiteUnits K) :
    jointIdele K x = 1 :=
  (joint_eq_one ..).mpr ⟨_, h, rfl⟩

theorem jointIdele_eq_one (x : Idele K) : jointIdele K x = 1 ↔
    ∃ a : Kˣ, x / Idele.principal K a ∈ Idele.finiteUnits K := by
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := (joint_eq_one ..).mp h
    have : IdeleClass.mk K (x / y) = 1 := by rw [map_div, div_eq_one]; exact he.symm
    obtain ⟨a, ha⟩ := (IdeleClass.mk_eq_one _).mp this
    exact ⟨a, by rw [ha, div_div_cancel]; exact hy⟩
  · rintro ⟨a, ha⟩
    simpa using jointIdele_eq_one_of_mem K ha

/-- Joint projection on archimedean ideles. -/
@[expose] def jointArch : ArchIdele K →ₜ* Multiplicative ℝ × PicZero K :=
  (jointIdele K).comp (Idele.ofArch K)

theorem jointArch_archPart {x : Idele K} (hx : x ∈ Idele.level ∅) :
    jointArch K (Idele.archPart K x) = jointIdele K x := by
  change jointIdele K (Idele.ofArch K _) = _
  rw [eq_comm, ← div_eq_one, ← map_div]
  apply jointIdele_eq_one_of_mem
  simpa [Idele.mem_finiteUnits] using (Idele.mem_level_empty _).mp hx

theorem isOpenMap_jointArch : IsOpenMap (jointArch K) := by
  intro V hV
  let U := (Idele.level (K := K) ∅ : Set (Idele K)) ∩ Idele.archPart K ⁻¹' V
  have hU : IsOpen U :=
    (Idele.isOpen_level ∅).inter (hV.preimage (Idele.archPart K).continuous)
  have e : jointIdele K '' U = jointArch K '' V := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, ⟨hx, hv⟩, rfl⟩
      exact ⟨_, hv, jointArch_archPart K hx⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨Idele.ofArch K x, by simp [U, Idele.mem_level_empty, hx], rfl⟩
  rw [← e]
  exact (isOpenQuotientMap_jointIdele K).isOpenMap _ hU

theorem countable_jointArch_ker : Set.Countable ((jointArch K).ker : Set (ArchIdele K)) := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have : Countable Kˣ := Units.val_injective.countable
  apply (Set.countable_range (fun a => Idele.archPart K (Idele.principal K a))).mono
  intro x hx
  obtain ⟨a, ha⟩ := (jointIdele_eq_one ..).mp hx
  refine ⟨a, ?_⟩
  funext v
  simp only [Idele.archPart_apply]
  exact (div_eq_one.mp (by simpa using (Idele.mem_finiteUnits.mp ha).2 v)).symm

end PicZero

end OAI.NumberTheory.Langlands
