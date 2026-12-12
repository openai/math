module

public import OAI.NumberTheory.Transcendence.Geo.An.StalkQuot
public import OAI.NumberTheory.Transcendence.Geo.An.StalkSmooth
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Defs
import OAI.NumberTheory.Transcendence.Geo.An.PrincipalFlat
import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison
import OAI.NumberTheory.Transcendence.Geo.An.Noetherian
import OAI.NumberTheory.Transcendence.Geo.An.HolDomain
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
import OAI.NumberTheory.Transcendence.Geo.Ideal.Map
import OAI.NumberTheory.Transcendence.Geo.Ideal.Point
import OAI.NumberTheory.Transcendence.Geo.Point.AffSpace

/-!
# Flatness of analytic local rings

For a scheme locally of finite type over a subfield of ℂ, the analytic local
rings are Noetherian and faithfully flat over the corresponding algebraic
local rings.

Proof: first in the smooth case, cut by a regular parameter hypersurface and
lift flatness, using the analytic quotient description, tangent comparison,
and Noetherianity from Weierstrass. Then by local embeddings in affine space.
-/

@[expose] public section

noncomputable section

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry.Scheme

universe u

namespace IdealSheafData

theorem exists_stalk_qs {X : Scheme.{u}} [QuasiSeparatedSpace X]
    (x : X) (I : Ideal (X.Os x)) : ∃ J : X.IdealSheafData, J.stalk x = I := by
  have : IsPreimmersion (X.ptOs x).hom := inferInstanceAs (IsPreimmersion (X.fromSpecStalk x))
  have : QuasiCompact (X.ptOs x).hom := by infer_instance
  refine ⟨(Sp.ideal I).map (X.ptOs x).hom, Sp.ideal_injective ?_⟩
  rw [← eval_ptOs, ideal_eval, comap_map]

end IdealSheafData

namespace Hom

variable {X : Scheme.{0}} {k : Type} [Field k]
  {π : X ⟶ Sp k} {s : (Sp k).pt ℂ}

private theorem exists_jet_ne {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (h : ¬ IsField A) : ∃ t, jet A t ≠ 0 := by
  by_contra! hh
  apply h
  apply isField_iff_maximalIdeal_eq.mpr
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) _
    (isNoetherian_def.mp inferInstance _) ?_ (jacobson_eq_maximalIdeal _ bot_ne_top).ge
  intro t ht
  rw [smul_eq_mul, ← pow_two]
  exact (Ideal.toCotangent_eq_zero _ _).mp (hh ⟨t, ht⟩)

private theorem slice (x : π.An s) [QuasiSeparatedSpace X]
    (I : Ideal (X.Os x.val.support)) (hI : I ≤ maximalIdeal _) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X), IsClosedImmersion f ∧
      (∃ y, f.an rfl y = x) ∧ f.ker.stalk x.val.support = I := by
  obtain ⟨J, e⟩ := IdealSheafData.exists_stalk_qs _ I
  refine ⟨_, J.subschemeι, inferInstance, ?_, by rwa [J.ker_subschemeι]⟩
  have h : J.eval x.val = ⊥ := (Ideal.eq_bot_or_top _).resolve_right (by
    rwa [← Ne.eq_def, J.eval_ne_top_iff, J.mem_support_iff_stalk_le, e])
  obtain ⟨y, ey⟩ := (J.eval_eq_bot_iff_exists _).mp h
  exact ⟨⟨y, (pt.pt_comp _ _ _).trans (by rw [ey]; exact x.property)⟩, Subtype.ext ey⟩

section Smooth
variable {S : Scheme.{0}} {ρ : X ⟶ S} {b : S.pt ℂ} {x : ρ.An b}

theorem Coord.anOs_ne_zero {ι : Type*} {z : ι → X.Os x.val.support}
    (hz : ρ.Coord x.val.support z) (i : ι) : ρ.anOs x (z i) ≠ 0 := by
  intro he
  obtain ⟨v, hv⟩ := hz.surjective_tangentEval (fun _ ↦ 1)
  obtain ⟨v, rfl⟩ := hz.smoothAt.bijective_tgToTangent.2 v
  apply zero_ne_one (α := ℂ)
  have h : ρ.tgToTangent x v (z i) = 1 := congrFun hv i
  rwa [tgToTangent_apply, he, map_zero, map_zero] at h

theorem SmoothAt.noetherian_AOs (h : ρ.SmoothAt x.val.support) :
    IsNoetherianRing (ρ.AOs x) :=
  letI := h.hasDim_an.noetherian_holOs
  isNoetherianRing_of_ringEquiv _ (RingEquiv.ofBijective _ h.bijective_anHolOs).symm

theorem SmoothAt.isDomain_AOs (h : ρ.SmoothAt x.val.support) : IsDomain (ρ.AOs x) :=
  letI := h.hasDim_an.isDomain_holOs
  h.bijective_anHolOs.1.isDomain _

end Smooth

private theorem smooth_case [LocallyOfFiniteType π] (x : π.An s)
    (h : π.SmoothAt x.val.support) : (π.anOs x).Flat := by
  have : CharZero k := ⟨fun i j e ↦ by simpa using congrArg s.toRingHom e⟩
  induction n : π.rdim x.val.support using Nat.strong_induction_on generalizing X with
  | h _ ih =>
    by_cases hf : IsField (X.Os x.val.support)
    · exact RingHom.Flat.of_isField hf _
    have := LocallyOfFiniteType.isLocallyNoetherian π
    have := h.isRegularLocalRing
    obtain ⟨t, ht⟩ := exists_jet_ne hf
    have hc : π.Coord x.val.support (fun _ : Unit ↦ t.val) :=
      (h.coord_iff_jet (fun _ ↦ t)).mpr (.of_subsingleton () ht)
    obtain ⟨Y, f, _, ⟨y, rfl⟩, hk⟩ := slice x (Ideal.span {t.val})
      (by rw [Ideal.span_singleton_le_iff_mem]; exact t.property)
    let x : π.An s := f.an rfl y
    have hk' : f.ker.stalk x.val.support = Ideal.span (Set.range fun _ : Unit ↦ t.val) := by
      rwa [Set.range_const]
    have hh : (f ≫ π).SmoothAt y.val.support :=
      Coord.closed (i := f) (t := fun _ : Unit ↦ t.val) hc (f.fpAt _) hk'
    have hg := ih _ (by
      rw [← n]
      change _ < π.rdim (f y.val.support)
      rw [Coord.rdim_closed (i := f) (z := y.val.support) (t := fun _ : Unit ↦ t.val) hc hk']
      simp) y hh rfl
    let p : X.Os x.val.support →+* _ := f.mapOs y.val.support
    have pk : RingHom.ker p = Ideal.span {t.val} := (f.stalk_ker _).symm.trans hk
    have hp : Function.Surjective p := f.stalkMap_surjective _
    have := h.noetherian_AOs
    have := h.isDomain_AOs
    apply RingHom.Flat.of_principal t.val p (f.anMapOs rfl y).toRingHom hp
      (f.anMapOs_surjective rfl y hp) (RingHom.ext (f.anMapOs_anOs rfl y)) pk.le _ _ _ hg
    · rw [f.anMapOs_ker rfl y hp]
      change (RingHom.ker p).map (π.anOs x) ≤ _
      rw [pk, Ideal.map_span, Set.image_singleton]
    · exact fun _ _ ↦ mul_left_cancel₀ (hc.anOs_ne_zero ())
    · rw [jacobson_eq_maximalIdeal _ bot_ne_top]
      exact map_maximalIdeal_le _ (Ideal.mem_map_of_mem _ t.property)

private theorem affine_case [LocallyOfFiniteType π] [IsAffine X] (x : π.An s) :
    IsNoetherianRing (π.AOs x) ∧ (π.anOs x).Flat := by
  obtain ⟨Y, ρ, _, f, _, e⟩ :
      ∃ (Y : Scheme.{0}) (ρ : Y ⟶ Sp k), Smooth ρ ∧
        ∃ f : X ⟶ Y, IsClosedImmersion f ∧ f ≫ ρ = π := by
    have : IsSFT π := {}
    let A := SFT.mk X π
    have : IsAffine A.X := ‹IsAffine X›
    obtain ⟨n, _, f, hf⟩ := A.exists_closedImmersion_affSpace
    exact ⟨_, 𝔸(n; Sp k) ↘ Sp k, inferInstance, f.hom, hf, f.over⟩
  have hp := f.stalkMap_surjective x.val.support
  have hs := ρ.smoothAt (f.an e x).val.support
  constructor
  · have := hs.noetherian_AOs
    exact isNoetherianRing_of_surjective _ _ (f.anMapOs e x).toRingHom
      (f.anMapOs_surjective e x hp)
  · rw [← CommRingCat.flat_ofHom_iff]
    apply MorphismProperty.of_isPushout (f.isPushout_anOs e x hp).flip
    rw [CommRingCat.flat_ofHom_iff]
    exact smooth_case _ hs

private theorem general_case [LocallyOfFiniteType π] (x : π.An s) :
    IsNoetherianRing (π.AOs x) ∧ (π.anOs x).Flat := by
  obtain ⟨U, hx⟩ := IdealSheafData.exists_mem_affine x.val.support
  have : IsAffine U.val := U.property
  let f := U.val.ι
  have hh : x ∈ Set.range (U.val.ι.an rfl) := by
    rw [range_an_support, Opens.range_ι]
    exact hx
  obtain ⟨y, rfl⟩ := hh
  let e : π.AOs (f.an rfl y) ≃+* (f ≫ π).AOs y :=
    RingEquiv.ofBijective (f.anMapOs rfl y) (f.mapASheaf_bijective_open rfl y)
  obtain ⟨_, hy⟩ := affine_case y
  refine ⟨isNoetherianRing_of_ringEquiv _ e.symm, ?_⟩
  have hp : (f.mapOs y.val.support).Flat := RingHom.Flat.of_bijective
    ((ConcreteCategory.isIso_iff_bijective (f.stalkMap _)).mp inferInstance)
  have eq : π.anOs (f.an rfl y) = e.symm.toRingHom.comp
      (((f ≫ π).anOs y).comp (f.mapOs y.val.support)) :=
    RingHom.ext fun _ ↦ e.eq_symm_apply.mpr (f.anMapOs_anOs rfl y _)
  change (π.anOs (f.an rfl y)).Flat
  rw [eq]
  exact (hp.comp hy).comp (.of_bijective e.symm.bijective)

variable (π) [LocallyOfFiniteType π]

theorem flat_anOs (x : π.An s) : (π.anOs x).Flat :=
  (general_case x).2

theorem faithfullyFlat_anOs (x : π.An s) : (π.anOs x).FaithfullyFlat := by
  let := (π.anOs x).toAlgebra
  have : Module.Flat _ _ := π.flat_anOs x
  have : IsLocalHom (algebraMap (X.Os x.val.support) (π.AOs x)) :=
    inferInstanceAs (IsLocalHom (π.anOs x))
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

theorem injective_anOs (x : π.An s) : Function.Injective (π.anOs x) :=
  (π.faithfullyFlat_anOs x).injective

open Limits in
theorem noetherian_AOs {S : Scheme.{0}} (ρ : X ⟶ S) [LocallyOfFiniteType ρ]
    {b : S.pt ℂ} (x : ρ.An b) : IsNoetherianRing (ρ.AOs x) := by
  let g : Sp ℂ ⟶ S := b.hom
  have h : x.val.hom ≫ ρ = 𝟙 _ ≫ g :=
    (congrArg pt.hom x.property).trans (Category.id_comp _).symm
  let z : (pullback ρ g).pt ℂ := ⟨pullback.lift _ _ h⟩
  let y : (pullback.snd ρ g).An _ := ⟨z, rfl⟩
  have e : (pullback.fst ρ g).pt y.val = x.val := pt.ext (pullback.lift_fst _ _ h)
  have := (general_case y).1
  exact isNoetherianRing_of_ringEquiv _
    (RingEquiv.ofBijective _ ((IsPullback.of_hasPullback ρ g).mapAOs_bijective y x e)).symm

end Hom

end AlgebraicGeometry.Scheme
