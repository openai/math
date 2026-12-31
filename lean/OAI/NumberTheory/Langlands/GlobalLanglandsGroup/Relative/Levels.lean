module

public import OAI.NumberTheory.Langlands.GlobalBasic
public import OAI.NumberTheory.Langlands.MotionIndex
import OAI.NumberTheory.Langlands.Hom

/-!
# Relative Weil groups and projections
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Relative

open Langlands

open Langlands.GW Function Topology

open scoped commutatorElement
open _root_.Subgroup

variable {F : Type} [Field F] [NumberField F] (i : ClosureHom ℚ F)

abbrev Cut (F : Type) [Field F] := OpenNormalSubgroup (AbsGal F)

@[expose] def pre (U : Cut F) : Subgroup (GW i) :=
  U.toSubgroup.comap (ZF.gal _ i).toMonoidHom

@[expose] def N (U : Cut F) : Subgroup (GW i) := ⁅pre i U, pre i U⁆.topologicalClosure

abbrev Rel (U : Cut F) := GW i ⧸ N i U

instance (U : Cut F) : (pre i U).Normal := by unfold pre; infer_instance
instance (U : Cut F) : (N i U).Normal :=
  Subgroup.is_normal_topologicalClosure _

lemma N_mono : Monotone (N i) :=
  fun _ _ h => topologicalClosure_mono (commutator_mono (comap_mono h) (comap_mono h))

variable {E : Type} [Field E] [NumberField E]

@[expose] def cut (f : ClosureHom F E) (h : f.base.IsGalois) : Cut F :=
  ⟨f.openRange f.finite, (f.normal_range_iff f.finite).mpr h⟩

lemma pre_cut (f : ClosureHom F E) (h : f.base.IsGalois) : pre i (cut f h) =
    (MotionArc.incl (ι := i) _ f rfl).map.toMonoidHom.range :=
  Subgroup.ext fun z => (MotionArc.mem_range_map (.incl _ f rfl) z).symm

lemma exists_cut (U : Cut F) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : ClosureHom F E)
      (h : f.base.IsGalois), cut f h = U := by
  obtain ⟨E, _, f, hf, hr⟩ := ClosureHom.exists_range U.toOpenSubgroup
  let := f.base.toAlgebra
  have : Module.Finite F E := hf
  let := NumberField.of_module_finite F E
  have hg : f.base.IsGalois := (f.normal_range_iff hf).mp (by rw [hr]; infer_instance)
  refine ⟨E, _, inferInstance, f, hg, ?_⟩
  ext x
  change x ∈ f.range ↔ _
  rw [hr]
  rfl

variable (U : Cut F)

instance : IsClosed (N i U : Set (GW i)) :=
  isClosed_closure

lemma N_time : N i U ≤ (MonoidHom.fst ..).ker := by
  apply topologicalClosure_minimal
  · rw [commutator_le]
    intro x _ y _
    change ⁅x.1, y.1⁆ = 1
    rw [commutatorElement_eq_one_iff_mul_comm]; exact mul_comm ..
  exact isClosed_eq continuous_fst continuous_const

lemma N_separates [GlobalWeilLaws] (z : GW i) (h : ∀ U, z ∈ N i U) : z = 1 := by
  apply ZF.subtype_injective _ i
  rw [map_one]
  apply GlobalWeilLaws.model.separates
  intro L _ _ hL j
  have hj : j.base.IsGalois := by
    rw [Subsingleton.elim j.base (algebraMap ℚ L), RingHom.isGalois_algebraMap]
    exact hL
  let U0 := cut j hj
  let V : Cut F :=
    ⟨OpenSubgroup.comap i.galMap.toMonoidHom i.galMap.continuous U0.toOpenSubgroup, by
      change (U0.toSubgroup.comap _).Normal
      infer_instance⟩
  have hr (x : GW i) (hx : x ∈ pre i V) :
      ZF.subtype _ i x ∈ Set.range (ZF.subtype _ j) := by
    rw [ZF.mem_range_subtype_iff, ← ZF.galMap_gal]; exact hx
  let H := (classArith j).toMonoidHom.ker.map (ZF.subtype _ j).toMonoidHom
  have hc : IsClosed (H : Set GlobalWeil) := by
    have he : IsClosedEmbedding (ZF.subtype GlobalWeilCompact j) := by
      have hm := ZF.subtype_isOpenEmbedding GlobalWeilCompact j
      exact ⟨hm.isEmbedding, Subgroup.isClosed_of_isOpen
        (ZF.subtype GlobalWeilCompact j).toMonoidHom.range hm.isOpen_range⟩
    have hcl : IsClosed ((classArith j).toMonoidHom.ker : Set (GW j)) := by
      rw [(GlobalWeilLaws.isTopAb_classArith j).ker]
      exact isClosed_closure
    exact he.isClosedMap _ hcl

  have hk : N i V ≤ H.comap (ZF.subtype _ i).toMonoidHom := by
    refine topologicalClosure_minimal _ ?_ (hc.preimage (ZF.subtype _ i).continuous)
    rw [commutator_le]
    intro x hx y hy
    obtain ⟨x', ex⟩ := hr x hx
    obtain ⟨y', ey⟩ := hr y hy
    refine ⟨⁅x', y'⁆, ?_, ?_⟩
    · change classArith j _ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm ..
    · change ZF.subtype _ j _ = ZF.subtype _ i _
      rw [map_commutatorElement, map_commutatorElement, ex, ey]
  obtain ⟨y, hy, he⟩ := hk (h V)
  exact ⟨y, he, hy⟩

@[expose] def proj : GW i →ₜ* Rel i U :=
  ⟨QuotientGroup.mk' _, (QuotientGroup.isQuotientMap_mk _).continuous⟩

@[expose] def down {U V : Cut F} (h : U ≤ V) : Rel i U →ₜ* Rel i V :=
  ⟨QuotientGroup.map _ _ (MonoidHom.id _) (N_mono i h),
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (proj i V).continuous⟩

lemma proj_surjective : Surjective (proj i U) :=
  (QuotientGroup.isQuotientMap_mk _).surjective

lemma down_proj {U V : Cut F} (h : U ≤ V) (z : GW i) :
    down i h (proj i U z) = proj i V z := rfl

lemma down_surjective {U V : Cut F} (h : U ≤ V) : Surjective (down i h) := by
  rintro y
  obtain ⟨x, rfl⟩ := proj_surjective i V y
  exact ⟨_, down_proj i h x⟩

lemma proj_proper : IsProperMap (proj i U) := by
  let t : Rel i U →* Multiplicative ℝ := QuotientGroup.lift _ (MonoidHom.fst ..) (N_time i U)
  have hc : Continuous t :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr continuous_fst
  exact isProperMap_of_comp_of_t2 (proj i U).continuous hc isProperMap_fst_of_compactSpace

@[expose] def toProd : GW i →ₜ* (∀ U, Rel i U) :=
  ⟨MonoidHom.pi fun V => (proj i V).toMonoidHom, continuous_pi fun V => (proj i V).continuous⟩

local instance cut_inhabited : Inhabited (Cut F) :=
  ⟨⟨⊤, show (⊤ : Subgroup _).Normal by infer_instance⟩⟩

/-- Tate inverse limit axiom. -/
theorem limit [GlobalWeilLaws] :
    IsClosedEmbedding (toProd i) ∧
    ∀ x, x ∈ Set.range (toProd i) ↔ ∀ U V (h : U ≤ V), down i h (x U) = x V := by
  constructor
  · have hp : IsProperMap (toProd i) := by
      apply isProperMap_of_comp_of_t2 (toProd i).continuous (continuous_apply default)
      exact proj_proper i _
    refine .of_continuous_injective_isClosedMap (toProd i).continuous ?_ hp.isClosedMap
    rw [injective_iff_map_eq_one]
    exact fun z hz => N_separates i z fun U =>
      (QuotientGroup.eq_one_iff _).mp (congrFun hz U)
  intro x
  constructor
  · rintro ⟨z, rfl⟩ U V h
    exact down_proj i h z
  intro hx
  let s (U) := proj i U ⁻¹' {x U}
  have hc (U) : IsCompact (s U) := (proj_proper i U).isCompact_preimage isCompact_singleton
  have hm : Monotone s := by
    intro U V h z (hz : proj i U z = x U)
    change proj i V z = x V
    rw [← down_proj i h, hz, hx]
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s
    hm.directed_ge (fun U => proj_surjective i U _) hc (fun U => (hc U).isClosed)
  exact ⟨z, funext fun U => Set.mem_iInter.mp hz U⟩

lemma small [GlobalWeilLaws] {S : Set (GW i)} (h : S ∈ 𝓝 1) :
    ∃ U, (N i U : Set (GW i)) ⊆ S := by
  obtain ⟨t, ht, ho, h1⟩ := mem_nhds_iff.mp h
  by_contra! hn
  let s (U) := proj i U ⁻¹' {1} ∩ tᶜ
  have eq (U z) : z ∈ s U ↔ z ∈ N i U ∧ z ∉ t :=
    and_congr_left' (QuotientGroup.eq_one_iff z)
  have hc (U) : IsCompact (s U) :=
    ((proj_proper i U).isCompact_preimage isCompact_singleton).inter_right ho.isClosed_compl
  have hm : Monotone s := by
    intro U V h z
    rw [eq, eq]
    exact fun hz => ⟨N_mono i h hz.1, hz.2⟩
  have he (U) : (s U).Nonempty := by
    obtain ⟨z, hz, hzs⟩ := Set.not_subset.mp (hn U)
    exact ⟨z, (eq U z).mpr ⟨hz, fun hzt => hzs (ht hzt)⟩⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s
    hm.directed_ge he hc (fun U => (hc U).isClosed)
  simp only [Set.mem_iInter, eq] at hz
  have hz1 := N_separates i z fun U => (hz U).1
  exact (hz default).2 (hz1.symm ▸ h1)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Relative
