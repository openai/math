module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.Basic

/-!
# Ideals of scheme-theoretic images

Stalks on the image, for quasi-compact maps inducing
the topology. Also restriction of kernel to an open.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Filter Topology

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ Y)

lemma stalk_map_le (x : X) :
    (I.map f).stalk (f x) ≤ (I.stalk x).comap (f.mapOs x) := by
  rw [← Ideal.map_le_iff_le_comap, ← stalk_comap]
  exact stalk_mono (I.comap_map_le f) x

variable [QuasiCompact f]

lemma mem_stalk_map_iff {y : Y} {s : Y.Raw} (hs : Y.RegAt y s) :
    s y ∈ (I.map f).stalk y ↔
      ∀ᶠ x in Filter.comap f (𝓝 y), f.rawMap s x ∈ I.stalk x := by
  constructor
  · intro h
    exact ⟨{z | s z ∈ (I.map f).stalk z}, (I.map f).eventually_mem_stalk hs h,
      fun x hx => I.stalk_map_le f x hx⟩
  · rintro ⟨V,hV,h⟩
    apply ((I.subschemeι ≫ f).mem_stalk_ker_iff hs).mpr
    refine ⟨V,hV,fun x hx => ?_⟩
    change (I.subschemeι ≫ f).rawMap s x = 0
    rw [Hom.comp_rawMap, RingHom.comp_apply, Hom.rawMap_apply,
      ← RingHom.mem_ker, ker_mapOs_subschemeι]
    exact @h (I.subschemeι x) hx

lemma stalk_map_of_isInducing (hf : IsInducing f) (x : X) :
    (I.map f).stalk (f x) = (I.stalk x).comap (f.mapOs x) := by
  refine le_antisymm (I.stalk_map_le f x) ?_
  intro a ha
  obtain ⟨s,hs,rfl⟩ := Y.exists_regAt a
  rw [mem_stalk_map_iff _ _ hs, ← hf.nhds_eq_comap]
  exact I.eventually_mem_stalk (hs.map f x) ha

lemma stalk_map [IsPreimmersion f] (x : X) :
    (I.map f).stalk (f x) = (I.stalk x).comap (f.mapOs x) :=
  I.stalk_map_of_isInducing f f.isEmbedding.isInducing x

lemma comap_map [IsPreimmersion f] : (I.map f).comap f = I := by
  apply ext_stalk
  intro x
  rw [stalk_comap, stalk_map]
  exact Ideal.map_comap_of_surjective _ (f.stalkMap_surjective x) _

lemma comap_ker_of_isOpenImmersion {X' Y' : Scheme.{u}} {g : Y' ⟶ Y}
    [IsOpenImmersion g] {f' : X' ⟶ Y'} {i : X' ⟶ X}
    (sq : IsPullback f' i g f) : f.ker.comap g = f'.ker :=
  IdealSheafData.ext (funext fun U => (ideal_comap_of_isOpenImmersion ..).trans
    (ker_ideal_of_isPullback_of_isOpenImmersion _ _ _ _ sq U).symm)

end AlgebraicGeometry.Scheme.IdealSheafData
