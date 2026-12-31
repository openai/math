module

public import OAI.NumberTheory.Langlands.AdeleDiscrete
public import OAI.NumberTheory.Langlands.ProductFormula
public import OAI.NumberTheory.Langlands.FiniteUnits
import OAI.NumberTheory.Langlands.FractionalIdealOfIdele
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Compactness of the idele classes of modulus one

By ideal class group finiteness we can restrict to classes integral units
at all finite places. Then we can reduce their local moduli at infinity to a
compact set using Dirichlet's theorem, hence they are represented by a
compact set of ideles.
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

open Set Classical

namespace Idele

open Langlands

private def timeWindow (B : ℝ) : (v : Place K) → Set v.Compˣ
  | .finite v => v.toPlace.ringUnits
  | .infinite v => (fun z : v.Compˣ => (localTime _ z).toAdd) ⁻¹' Icc (-B) B

/-- Box with local times bounded at infinity. -/
private def timeBox (K : Type) [Field K] [NumberField K] (B : ℝ) : Set (Idele K) :=
  {x | ∀ v, x v ∈ timeWindow B v}

private theorem compact_box (B : ℝ) : IsCompact (timeBox K B) := by
  apply isCompact_box
  · rintro (v|v)
    · exact v.isCompact_ringUnits
    · exact (isProperMap_localTime v.Comp).isCompact_preimage
        (show IsCompact (Icc (-B) B) from isCompact_Icc)
  · exact Place.eventually_iff_finite.mpr (Eventually.of_forall (fun _ => Subset.rfl))

theorem time_level {x : Idele K} (hx : x ∈ level ∅) :
    (time K x).toAdd = ∑ v : InfinitePlace K, (localTime _ (x v.toPlace)).toAdd := by
  rw [time_toAdd, ← (show Function.Injective (Place.infinite (K := K))
    from fun _ _ => Place.infinite.inj).tsum_eq, tsum_fintype]
  rintro (v|v) hv
  · have h := (v.mem_ringUnits_iff_modulusUnits _).mp ((mem_level_empty _).mp hx v)
    simp [localTime_eq, h] at hv
  · exact ⟨_, rfl⟩

open NumberField.Units.dirichletUnitTheorem

private theorem bound_all {ι : Type} [Fintype ι] (a : ι) (f : ι → ℝ)
    (hs : ∑ i, f i = 0) {B : ℝ} (h : 0 < B) (hf : ∀ i ≠ a, |f i| ≤ B) :
    ∀ i, |f i| ≤ (Fintype.card ι + 1 : ℝ) * B := by
  intro i
  rcases eq_or_ne i a with rfl|hne
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
    rw [eq_neg_of_add_eq_zero_left hs, abs_neg]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _
      B (fun j hj => hf j (Finset.mem_erase.mp hj).1)).trans ?_)
    rw [nsmul_eq_mul]
    gcongr
    exact_mod_cast Nat.le_succ_of_le (Finset.card_le_univ _)
  · exact (hf _ hne).trans (le_mul_of_one_le_left h.le (by simp))

/-- Units in the field. -/
@[expose] def fromUnit (K : Type) [Field K] [NumberField K] : (𝓞 K)ˣ →* Kˣ :=
  Units.map (algebraMap (𝓞 K) K).toMonoidHom

theorem principal_fromUnit_mem_level (u : (𝓞 K)ˣ) :
    principal K (fromUnit K u) ∈ level ∅ := by
  apply (mem_level_empty _).mpr
  intro v
  have h (a : (𝓞 K)ˣ) : (principal K (fromUnit K a) v.toPlace).val ∈ v.toPlace.ring := by
    rw [principal_apply_val, Place.mem_finite_ring, Place.norm_algebraMap]
    exact v.abv_int_le_one a
  exact ⟨h u, h (u⁻¹)⟩

private theorem localTime_unit (u : Additive ((𝓞 K)ˣ))
    (v : InfinitePlace K) (hv : v ≠ w₀) :
    (localTime _ (principal K (fromUnit K u.toMul) v.toPlace)).toAdd =
      -(Units.logEmbedding K u) ⟨v, hv⟩ := by
  rw [localTime_norm, principal_apply_val, Place.norm_algebraMap, v.absDegree_comp]
  rfl

variable (K)

private theorem dirichlet_bound :
    ∃ B, 0 < B ∧ ∀ f : logSpace K, ∃ u, ‖f - Units.logEmbedding K u‖ ≤ B := by
  let b := (Units.basisUnitLattice K).ofZLatticeBasis ℝ (Units.unitLattice K)
  obtain ⟨B, hB, h⟩ := (ZSpan.fundamentalDomain_isBounded b).exists_pos_norm_le
  refine ⟨B, hB, fun f => ?_⟩
  have hs : Submodule.span ℤ (range b) ≤ Units.unitLattice K :=
    ((Units.basisUnitLattice K).ofZLatticeBasis_span ..).le
  obtain ⟨u, hu⟩ := hs (ZSpan.floor b f).property
  refine ⟨u, ?_⟩
  rw [show Units.logEmbedding K u = _ from hu.2]
  exact h _ (ZSpan.fract_mem_fundamentalDomain b f)

private theorem representatives :
    ∃ s : Set (Idele K), IsCompact s ∧
    ∀ x ∈ modOne K, x ∈ level ∅ → ∃ a, x * principal K a ∈ s := by
  obtain ⟨B, hB, h⟩ := dirichlet_bound K
  refine ⟨_, compact_box ((Fintype.card (InfinitePlace K) + 1 : ℝ) * B), fun x hx hx' => ?_⟩
  let f : logSpace K := fun v => (localTime _ (x v.val.toPlace)).toAdd
  obtain ⟨u, hu⟩ := h f
  refine ⟨fromUnit K u.toMul, ?_⟩
  let y := x * principal K (fromUnit K u.toMul)
  have hy : y ∈ level ∅ := mul_mem hx' (principal_fromUnit_mem_level _)
  have ht : time K y = 1 := by simp [y, (mem_modOne_iff_time ..).mp hx]
  rintro (v|v)
  · exact (mem_level_empty y).mp hy v
  · refine abs_le.mp (bound_all w₀ (fun w => (localTime _ (y w.toPlace)).toAdd) ?_ hB ?_ v)
    · rw [← time_level hy, ht]; rfl
    · intro w hw
      dsimp only [y]
      rw [RestrictedProduct.units_mul_apply, map_mul, toAdd_mul, localTime_unit u w hw]
      exact (norm_le_pi_norm (f - Units.logEmbedding K u) ⟨w, hw⟩).trans hu

end Idele

namespace IdeleClass

open Analysis.Langlands

variable (K)

theorem isCompact_modOne : IsCompact (modOne K : Set (IdeleClass K)) := by
  obtain ⟨s, hs, h⟩ := Idele.representatives K
  let J := idealClass K '' (modOne K : Set (IdeleClass K))
  have (i : J) : ∃ x ∈ modOne K, idealClass K x = i.val := i.property
  choose g hg hg' using this
  have hc : IsCompact (⋃ i : J, (fun y => mk K y * g i) '' s) :=
    isCompact_iUnion (fun _ => hs.image ((mk K).continuous.mul continuous_const))
  refine hc.of_isClosed_subset (isClosed_modOne K) ?_
  intro x hx
  let i : J := ⟨_, x, hx, rfl⟩
  apply mem_iUnion.mpr
  refine ⟨i, ?_⟩
  have : x / g i ∈ level ∅ := by
    rw [← idealClass_eq_one, map_div, div_eq_one, hg']
  obtain ⟨y, hy, he⟩ := mem_level.mp this
  have hy' : y ∈ Idele.modOne K := by
    rw [← mk_mem_modOne, he]
    exact div_mem hx (hg i)
  obtain ⟨a, ha⟩ := h y hy' hy
  exact ⟨_, ha, by simp [he]⟩

instance : CompactSpace (modOne K) :=
  isCompact_iff_compactSpace.mp (isCompact_modOne K)

theorem isProperMap_modulus : IsProperMap (modulus K) := by
  have e : ⇑(modulus K) = Prod.snd ∘ (splitEquiv K).symm :=
    funext (fun x => (splitEquiv_symm_snd K x).symm)
  rw [e]
  exact isProperMap_snd_of_compactSpace.comp (splitEquiv K).symm.toHomeomorph.isProperMap

theorem isProperMap_time : IsProperMap (time K) :=
  negLogEquiv.toHomeomorph.isProperMap.comp (isProperMap_modulus K)

end IdeleClass

theorem Idele.split_mem_level (s : Set (Place K)) (x : ℝ≥0ˣ) :
    split K x ∈ level s := by
  rintro (v|v) -
  · rw [split_finite]; exact one_mem _
  · exact mem_ringUnits_infinite ..

namespace IdeleClass

theorem split_mem_level (s : Set (Place K)) (x : ℝ≥0ˣ) :
    split K x ∈ level s := by
  rw [← mk_split]
  exact mk_mem_level (Idele.split_mem_level s x)

variable (K)

theorem exists_level_eq_top : ∃ s : Finset (Place K), level (s : Set (Place K)) = ⊤ := by
  let U (s : Finset (Place K)) := (level (s : Set (Place K)) : Set (IdeleClass K))
  have hu : Monotone U := fun _ _ h => level_mono h
  obtain ⟨s, hs⟩ := (isCompact_modOne K).elim_directed_cover U (fun _ => isOpen_level _)
    (fun x _ => mem_iUnion.mpr (exists_finset_mem_level x)) hu.directed_le
  refine ⟨s, top_unique ?_⟩
  intro x _
  obtain ⟨⟨y, z⟩, rfl⟩ := (splitEquiv K).surjective x
  rw [splitEquiv_apply]
  exact mul_mem (hs y.property) (split_mem_level ..)

theorem eventually_level_eq_top :
    ∀ᶠ s : Finset (Place K) in atTop, level (s : Set (Place K)) = ⊤ := by
  obtain ⟨s, hs⟩ := exists_level_eq_top K
  filter_upwards [eventually_ge_atTop s] with t ht
  exact top_unique (hs ▸ level_mono (Finset.coe_subset.mpr ht))

end IdeleClass

end OAI.NumberTheory.Langlands
