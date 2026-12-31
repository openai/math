module

public import OAI.NumberTheory.Langlands.LocalArtin
public import OAI.NumberTheory.Langlands.LocalWeil.LocalMap
public import OAI.GroupTheory.Langlands.TopTransfer
public import OAI.NumberTheory.Langlands.LocalFieldTime

import OAI.GroupTheory.Langlands.TopAbMore
import OAI.NumberTheory.Langlands.LocalWeil.Dense
import OAI.NumberTheory.Langlands.LocalWeil.Topology

/-!
# Local class field theory

Interface. Results in namespace `LocalReciprocity`.
-/

public section

open OAI.GroupTheory.Langlands OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands

open Langlands.LocalWeil Topology

/-- Local reciprocity theorem.

Arithmetic class on Weil groups realizes topological abelianization,
functorially (inclusion of Weil groups corresponds to norm; transfer
corresponds to inclusion of fields). The time and valuation formulas
fix the Frobenius convention. -/
class LocalReciprocity : Prop where
  isTopAb_classArith (K : Type) [NontriviallyNormedField K] [LocalFld K] :
    IsTopAb (classArith K)
  classArith_map {K L : Type}
    [NontriviallyNormedField K] [LocalFld K] [NontriviallyNormedField L] [LocalFld L]
    (f : ClosureHom K L) (hf : Continuous f.base) (w : LocalWeil L) :
    classArith K (map f hf w) = f.base.normUnits (classArith L w)
  ver_classArith {K L : Type}
    [NontriviallyNormedField K] [LocalFld K] [NontriviallyNormedField L] [LocalFld L]
    (f : ClosureHom K L) (hf : Continuous f.base) (w : LocalWeil K) :
    ver (map f hf).toMonoidHom (classArith L).toMonoidHom w =
      Units.map f.base.toMonoidHom (classArith K w)
  localTime_classArith (K : Type) [NontriviallyNormedField K] [LocalFld K] (w : LocalWeil K) :
    localTime K (classArith K w) = ntime K w
  ordHom_classArith (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (w : LocalWeil K) : ordHom K (classArith K w) = degree K w

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.LocalReciprocity

open Langlands.LocalWeil Topology

variable [LocalReciprocity] (K : Type) [NontriviallyNormedField K] [LocalFld K]

theorem surjective_classArith : Function.Surjective (classArith K) :=
  (isTopAb_classArith K).surjective

theorem isProperMap_classArith : IsProperMap (classArith K) := by
  refine isProperMap_of_comp_of_t2 (classArith K).continuous
    (show Continuous (localTime K) from (localTime K).continuous) ?_
  rw [show (localTime K) ∘ _ = ntime K from funext (localTime_classArith K)]
  exact isProperMap_ntime K

theorem artLocal_classArith (w : LocalWeil K) :
    artLocal K (classArith K w) = TopAb.mk _ (toGalois K w) :=
  artLocal_classArith_of_isTopAb K (isTopAb_classArith K) w

theorem denseRange_artLocal : DenseRange (artLocal K) := by
  have h : DenseRange ((TopAb.mk _) ∘ toGalois K) :=
    (TopAb.surjective_mk _).denseRange.comp (denseRange_toGalois K) (TopAb.mk _).continuous
  exact h.mono (by rintro _ ⟨w, rfl⟩; exact ⟨_, artLocal_classArith K w⟩)

theorem exists_weil (a : Kˣ) (σ : AbsGal K) (h : artLocal K a = TopAb.mk _ σ) :
    ∃ w : LocalWeil K, classArith K w = a ∧ toGalois K w = σ :=
  lift_dense_topAb (toGalois K) (classArith K).toMonoidHom (artLocal K)
    (denseRange_toGalois K) (surjective_classArith K)
    ((isProperMap_classArith K).isCompact_preimage isCompact_singleton)
    (artLocal_classArith K) a σ h

section NA

variable [IsUltrametricDist K]

theorem injective_artLocal : Function.Injective (artLocal K) := by
  intro a b h
  obtain ⟨v, rfl⟩ := surjective_classArith K b
  rw [artLocal_classArith] at h
  obtain ⟨w, rfl, hw⟩ := exists_weil K _ _ h
  rw [injective_toGalois K hw]

theorem isClosedEmbedding_artLocal_ordHom :
    IsClosedEmbedding (fun a => (artLocal K a, ordHom K a)) := by
  have h : IsProperMap (ordHom K) := by
    refine isProperMap_of_comp_of_surj
      (show Continuous (classArith K) from (classArith K).continuous)
      (ordHom K).continuous ?_ (surjective_classArith K)
    rw [show _ ∘ (classArith K) = degree K from funext (ordHom_classArith K)]
    exact isProperMap_degree K
  have h' : IsProperMap (fun a => (artLocal K a, ordHom K a)) :=
    isProperMap_of_comp_of_t2 ((artLocal K).continuous.prodMk (ordHom K).continuous)
      continuous_snd h
  rw [IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap]
  exact ⟨h'.continuous, fun _ _ e => injective_artLocal K (congrArg Prod.fst e), h'.isClosedMap⟩

theorem degree_artLocal (a : Kˣ) (σ : AbsGal K) (h : artLocal K a = TopAb.mk _ σ) :
    (AbsGal.degree K σ).toAdd = ((ordHom K a).toAdd : ZHat) := by
  obtain ⟨w, rfl, rfl⟩ := exists_weil K _ _ h
  rw [degree_toGalois, ordHom_classArith]

theorem exists_artLocal (σ : AbsGal K) (n : ℤ) (h : (AbsGal.degree K σ).toAdd = (n : ZHat)) :
    ∃ a, artLocal K a = TopAb.mk _ σ ∧ (ordHom K a).toAdd = n := by
  obtain ⟨w, rfl, rfl⟩ := exists_lift_na σ n h
  exact ⟨_, artLocal_classArith K w, by rw [ordHom_classArith]⟩

end NA

theorem isTopAb_classGeom : IsTopAb (classGeom K) := by
  have : classGeom K = (classArith K)⁻¹ := by ext w : 1; exact classGeom_apply K w
  rw [this]
  exact (isTopAb_classArith K).inv

theorem localTime_classGeom (w : LocalWeil K) :
    localTime K (classGeom K w) = (ntime K w)⁻¹ := by
  rw [classGeom_apply, map_inv, localTime_classArith]

theorem modulus_classGeom (w : LocalWeil K) :
    (modulus K (classGeom K w) : ℝ) = Real.exp (ntime K w).toAdd := by
  rw [← exp_neg_localTime, localTime_classGeom, toAdd_inv, neg_neg]

variable {K} {L : Type} [NontriviallyNormedField L] [LocalFld L]
  (f : ClosureHom K L) (hf : Continuous f.base)

include hf

theorem classGeom_map (w : LocalWeil L) :
    classGeom K (map f hf w) = f.base.normUnits (classGeom L w) := by
  rw [classGeom_apply, classArith_map, classGeom_apply, map_inv]

theorem artLocal_norm (a : Lˣ) :
    artLocal K (f.base.normUnits a) = TopAb.map f.galMap (artLocal L a) := by
  obtain ⟨w, rfl⟩ := surjective_classArith L a
  rw [← classArith_map f hf, artLocal_classArith, toGalois_map, artLocal_classArith,
    TopAb.map_mk]

theorem norm_pullback (a : Kˣ) (σ : TopAb (AbsGal L))
    (h : artLocal K a = TopAb.map f.galMap σ) :
    ∃ b, f.base.normUnits b = a ∧ artLocal L b = σ := by
  obtain ⟨σ, rfl⟩ := TopAb.surjective_mk _ σ
  rw [TopAb.map_mk] at h
  obtain ⟨w, rfl, hw⟩ := exists_weil K _ _ h
  obtain ⟨v, rfl, rfl⟩ := map_pullback f hf w σ hw
  exact ⟨_, (classArith_map f hf v).symm, artLocal_classArith L v⟩

theorem mem_norm_iff (a : Kˣ) :
    a ∈ f.base.normUnits.range ↔
      artLocal K a ∈ (TopAb.map f.galMap).toMonoidHom.range := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨_, (artLocal_norm f hf b).symm⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨b, hb, -⟩ := norm_pullback f hf a σ hσ.symm
    exact ⟨b, hb⟩

theorem artLocal_map (a : Kˣ) :
    artLocal L (Units.map f.base.toMonoidHom a) =
      TopAb.transfer f.galMap (artLocal K a) := by
  obtain ⟨w, rfl⟩ := surjective_classArith K a
  have hfin := f.base.finite_of_continuous_local hf
  have hopen : IsOpenEmbedding f.galMap :=
    ⟨(f.galMap.continuous.isClosedEmbedding (f.injective_galMap hfin)).isEmbedding,
      f.isOpen_range hfin⟩
  rw [← ver_classArith f hf, artLocal_classArith, TopAb.transfer_mk _ hopen]
  refine (map_ver _ _ (artLocal L).toMonoidHom w).trans ?_
  have e : (artLocal L).toMonoidHom.comp (classArith L).toMonoidHom =
      (TopAb.mk _).toMonoidHom.comp (toGalois L).toMonoidHom :=
    MonoidHom.ext (artLocal_classArith L)
  rw [e]
  exact (ver_natural _ _ _ (toGalois K).toMonoidHom (toGalois L).toMonoidHom hopen.injective
    (injective_map f hf) (toGalois_map f hf) (by rw [range_map]; exact fun _ h => h)
    (index_map_eq f hf) w).symm

theorem ver_classGeom (w : LocalWeil K) :
    ver (map f hf).toMonoidHom (classGeom L).toMonoidHom w =
      Units.map f.base.toMonoidHom (classGeom K w) := by
  have e : (classGeom L).toMonoidHom = invMonoidHom.comp (classArith L).toMonoidHom :=
    MonoidHom.ext (classGeom_apply L)
  rw [e, ← map_ver, ver_classArith, classGeom_apply, map_inv]
  rfl

end OAI.NumberTheory.Langlands.LocalReciprocity
