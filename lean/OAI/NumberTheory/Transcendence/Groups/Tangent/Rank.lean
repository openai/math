module

public import OAI.NumberTheory.Transcendence.Groups.Tangent.Scalar
public import OAI.NumberTheory.Transcendence.Groups.Group.Descent
public import OAI.NumberTheory.Transcendence.Groups.Affine.Dimension
public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangent
public import Mathlib.RingTheory.Smooth.Locus
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion
import OAI.NumberTheory.Transcendence.Groups.Affine.Null
import Mathlib.RingTheory.Smooth.Flat

/-!
# Differential rank

* A dominant map has surjective tangent map on a nonempty open by generic smoothness;
  likewise surjective group homomorphisms at all points.
* Conversely if surjective at a smooth point of the source, the map is itself
  smooth there (formal coordinates) and the image is a neighborhood.
* Rank theorem: from a smooth affine into an arbitrary affine, dimension of the image
  equals maximum differential rank. Tangent dimension for a group.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Module Set Function

variable {X Y : Type} [Preaffine X] [Preaffine Y]
variable {f : X → Y} {x : X} {y : Y}

attribute [local instance] RingHom.ker_isPrime

/-! ## Localization and dual numbers -/

open scoped DualNumber

/-- Local ring at a point. -/
def coordsAt (x : X) := Localization.AtPrime (RingHom.ker (point x))

local notation "LA(" x ")" => Localization.AtPrime (RingHom.ker (point x))

instance (x : X) : CommRing (coordsAt x) := by unfold coordsAt; infer_instance
instance (x : X) : IsLocalRing (coordsAt x) :=
  (inferInstance : IsLocalRing LA(x))
instance (x : X) : Algebra (coords X) (coordsAt x) :=
  (inferInstance : Algebra (coords X) LA(x))
instance (x : X) : Algebra ℂ (coordsAt x) :=
  (inferInstance : Algebra ℂ LA(x))
instance (x : X) : IsScalarTower ℂ (coords X) (coordsAt x) :=
  (inferInstance : IsScalarTower ℂ (coords X) LA(x))
instance (x : X) : IsLocalization.AtPrime (coordsAt x) (RingHom.ker (point x)) :=
  (inferInstance : IsLocalization.AtPrime LA(x) (RingHom.ker (point x)))

/-- Evaluation from the local ring. -/
def localPoint (x : X) : coordsAt x →+* ℂ :=
  IsLocalization.lift (M := (RingHom.ker (point x)).primeCompl)
    (g := (point x).toRingHom) (fun a => isUnit_iff_ne_zero.mpr a.prop)

theorem localPoint_germ (x : X) (a : coords X) :
    localPoint x (algebraMap (coords X) (coordsAt x) a) = point x a :=
  IsLocalization.lift_eq _ _

theorem localPoint_const (x : X) (c : ℂ) :
    localPoint x (algebraMap ℂ (coordsAt x) c) = c := by
  rw [IsScalarTower.algebraMap_apply ℂ (coords X) _, localPoint_germ, AlgHom.commutes]
  rfl

instance (x : X) : IsLocalHom (localPoint x) :=
  .of_surjective (localPoint x) fun c => ⟨_, localPoint_const x c⟩

/-- Tangent space via local ring. -/
abbrev GermTangent (x : X) :=
  RingHom.Tangent (A := coordsAt x) (algebraMap ℂ (coordsAt x)) (localPoint x)

theorem germ_formallyEtale (x : X) :
    (algebraMap (coords X) (coordsAt x)).FormallyEtale :=
  .localization (RingHom.ker (point x)).primeCompl

namespace GermTangent

def restrict (x : X) : GermTangent x →ₗ[ℂ] ZTangent x where
  toFun D := ZTangent.mk
    { toFun := fun a => D (algebraMap (coords X) (coordsAt x) a)
      map_add' := by simp
      map_smul' := by
        intro c a
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, D.leibniz,
          D.base, localPoint_const, mul_zero, add_zero]
        rfl }
    (by
      intro a b
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, D.leibniz, localPoint_germ,
        point_apply]
      ring)
  map_add' _ _ := ZTangent.toDual_injective (LinearMap.ext fun _ => rfl)
  map_smul' _ _ := ZTangent.toDual_injective (LinearMap.ext fun _ => rfl)

theorem restrict_apply (D : GermTangent x) (a : coords X) :
    ZTangent.toDual (restrict x D) a = D (algebraMap (coords X) (coordsAt x) a) := rfl

theorem restrict_injective (x : X) : Injective (restrict x) := by
  intro D E h
  apply RingHom.Tangent.dualHom_injective
  apply IsLocalization.ringHom_ext (RingHom.ker (point x)).primeCompl
  ext a
  · rfl
  · exact congrArg (fun v : ZTangent x => ZTangent.toDual (x := x) v a) h

private theorem exists_lift (x : X) (y : Y) (g : coords Y →+* coordsAt x)
    (hg : g.FormallySmooth) (hc : g.comp (algebraMap ℂ _) = algebraMap ℂ _)
    (he : ∀ a, localPoint x (g a) = point y a) (D : ZTangent y) :
    ∃ E : GermTangent x, ∀ a, E (g a) = ZTangent.toDual D a := by
  have hsq : (DualNumber.red ℂ).comp D.jet.toRingHom = (localPoint x).comp g := by
    refine RingHom.ext fun a => ?_
    change (D.jet a).fst = localPoint x (g a)
    rw [he, ZTangent.fst_jet, point_apply]
  obtain ⟨b, hb, hb'⟩ := hg.lift (p := DualNumber.red ℂ)
    DualNumber.red_surjective DualNumber.red_nilpotent hsq
  have hb'' : b.comp (algebraMap ℂ (coordsAt x)) =
      (algebraMap ℂ ℂ[ε]).comp ((localPoint x).comp (algebraMap ℂ _)) := by
    conv_lhs => rw [← hc, ← RingHom.comp_assoc, hb']
    refine RingHom.ext fun c => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      localPoint_const]
    exact D.jet.commutes c
  obtain ⟨E, rfl⟩ := RingHom.Tangent.exists_dualHom b hb hb''
  exact ⟨E, fun a => congrArg TrivSqZeroExt.snd (RingHom.congr_fun hb' a)⟩

theorem restrict_surjective (x : X) : Surjective (restrict x) := by
  intro D
  obtain ⟨E, h⟩ := exists_lift x x _ (germ_formallyEtale x).formallySmooth
    (IsScalarTower.algebraMap_eq ..).symm (localPoint_germ _) D
  exact ⟨E, ZTangent.toDual_injective (LinearMap.ext h)⟩

end GermTangent

/-- Formal smoothness of the local ring (smooth point for finite type). -/
def ZSmoothAt (x : X) : Prop := Algebra.FormallySmooth ℂ (coordsAt x)

theorem zSmoothAt_of_affineSmooth [Algebra.FormallySmooth ℂ (coords X)] (x : X) :
    ZSmoothAt x := by
  rw [ZSmoothAt, ← RingHom.formallySmooth_algebraMap,
    IsScalarTower.algebraMap_eq ℂ (coords X) _]
  exact .comp (RingHom.formallySmooth_algebraMap.mpr inferInstance)
    (germ_formallyEtale x).formallySmooth

theorem zSmoothAt_group [Group X] [RegularMul X] [Affine X] (x : X) : ZSmoothAt x :=
  haveI := smooth_group X
  zSmoothAt_of_affineSmooth x

namespace Regular

def SmoothAt (hf : Regular f) (x : X) : Prop :=
  letI := hf.pullAlgebra
  Algebra.IsSmoothAt (coords Y) (RingHom.ker (point x))

def germPull (hf : Regular f) (x : X) : coords Y →ₐ[ℂ] coordsAt x :=
  (IsScalarTower.toAlgHom ℂ (coords X) (coordsAt x)).comp hf.pull

theorem germPull_eval (hf : Regular f) (x : X) (a : coords Y) :
    localPoint x (hf.germPull x a) = point (f x) a :=
  localPoint_germ x (hf.pull a)

theorem smoothAt_iff (hf : Regular f) (x : X) :
    hf.SmoothAt x ↔ (hf.germPull x).toRingHom.FormallySmooth := by
  let := hf.pullAlgebra
  exact RingHom.formallySmooth_algebraMap (R := coords Y) (S := LA(x)) |>.symm

theorem surjective_dmapTo_of_smoothAt (hf : Regular f) (e : f x = y)
    (h : hf.SmoothAt x) : Surjective (hf.dmapTo e) := by
  subst y
  intro D
  obtain ⟨E, hE⟩ := GermTangent.exists_lift x (f x) _ ((hf.smoothAt_iff x).mp h)
    (hf.germPull x).comp_algebraMap (hf.germPull_eval x) D
  exact ⟨GermTangent.restrict x E, ZTangent.toDual_injective (LinearMap.ext hE)⟩

theorem surjective_dmapTo_of_surjective [Group X] [RegularMul X] [Affine X]
    [Group Y] [RegularMul Y] [ZFiniteType Y]
    (f : X →* Y) (hf : Regular f) (hs : Surjective f) (e : f x = y) :
    Surjective (hf.dmapTo e) :=
  hf.surjective_dmapTo_of_smoothAt e <| (hf.smoothAt_iff x).mpr <|
    (hf.smooth_of_surjective hs).formallySmooth.comp (germ_formallyEtale x).formallySmooth

/-- For a dominant map, surjectivity holds on a nonempty open. -/
theorem exists_zOpen_surjective_dmap [Affine X] [ZFiniteType Y] [Nonempty Y]
    (hf : Regular f) (hd : zClosure (range f) = univ) :
    ∃ s : Set X, ZOpen s ∧ s.Nonempty ∧ ∀ x ∈ s, Surjective (hf.dmap x) := by
  obtain ⟨s, ho, hne, hs⟩ := hf.exists_zOpen_isSmoothAt hd
  exact ⟨s, ho, hne, fun x hx => hf.surjective_dmapTo_of_smoothAt rfl (hs x hx)⟩

end Regular

/-! ## Smoothness criterion -/

section

variable [ZFiniteType X] {ι : Type}

open ZTangent

theorem ZTangent.exists_coords (L : ZTangent x →ₗ[ℂ] (ι → ℂ)) :
    ∃ z : ι → coords X, ∀ (D : ZTangent x) i, toDual (x := x) D (z i) = L D i := by
  have h : Surjective ((toDual (x := x)).flip) := by
    rw [← LinearMap.dualMap_injective_iff]
    intro a b
    obtain ⟨D, rfl⟩ := (evalEquiv ℂ (ZTangent x)).surjective a
    obtain ⟨E, rfl⟩ := (evalEquiv ℂ (ZTangent x)).surjective b
    intro he
    replace he : D = E := toDual_injective he
    rw [he]
  choose z hz using (fun i : ι => h ((LinearMap.proj i).comp L))
  exact ⟨z, fun D i => LinearMap.congr_fun (hz i) D⟩

instance (x : X) : Algebra.EssFiniteType ℂ (coordsAt x) :=
  have := Algebra.EssFiniteType.of_isLocalization (coordsAt x) (RingHom.ker (point x)).primeCompl
  .comp ℂ (coords X) _

theorem unramCoord_of_tangent (z : ι → coords X)
    (hz : ∀ D : ZTangent x, (∀ i, toDual D (z i) = 0) → D = 0) :
    (algebraMap ℂ (coordsAt x)).UnramCoord
      (fun i => algebraMap (coords X) (coordsAt x) (z i)) := by
  let := (localPoint x).toAlgebra
  have : IsLocalHom (algebraMap (coordsAt x) ℂ) := inferInstanceAs (IsLocalHom (localPoint x))
  apply RingHom.UnramCoord.of_linearMap (K := ℂ)
  intro l h
  apply (RingHom.Tangent.cotangentEquiv ℂ (coordsAt x) ℂ).injective
  apply GermTangent.restrict_injective
  rw [map_zero, map_zero]
  exact hz _ h

theorem formalCoord_of_tangent (h : ZSmoothAt x) (z : ι → coords X)
    (hz : ∀ v : ι → ℂ, ∃ D : ZTangent x, ∀ i, toDual D (z i) = v i) :
    (algebraMap ℂ (coordsAt x)).FormalCoord
      (fun i => algebraMap (coords X) (coordsAt x) (z i)) := by
  let := (localPoint x).toAlgebra
  have : IsLocalHom (algebraMap (coordsAt x) ℂ) := inferInstanceAs (IsLocalHom (localPoint x))
  apply RingHom.FormalCoord.of_linearMap (S := ℂ) h
  intro v
  obtain ⟨D, hD⟩ := hz v
  obtain ⟨E, rfl⟩ := GermTangent.restrict_surjective x D
  obtain ⟨l, rfl⟩ := (RingHom.Tangent.cotangentEquiv ℂ (coordsAt x) ℂ).surjective E
  exact ⟨l, hD⟩

end

namespace Regular

def localPull (hf : Regular f) (x : X) :
    coordsAt (f x) →ₐ[ℂ] coordsAt x :=
  IsLocalization.liftAlgHom (M := (RingHom.ker (point (f x))).primeCompl)
    (f := hf.germPull x) (fun a => by
      rw [← isUnit_map_iff (localPoint x), germPull_eval]
      exact isUnit_iff_ne_zero.mpr a.prop)

theorem localPull_germ (hf : Regular f) (x : X) (a : coords Y) :
    hf.localPull x (algebraMap (coords Y) _ a) =
      algebraMap (coords X) _ (hf.pull a) :=
  by rw [localPull, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]; rfl

variable [ZFiniteType X] [ZFiniteType Y]

/-- Submersion criterion: if the source point is smooth, surjectivity suffices
(even without assuming smoothness of the target). -/
theorem smoothAt_iff_surjective_dmap (hf : Regular f) (hx : ZSmoothAt x) :
    hf.SmoothAt x ↔ Surjective (hf.dmap x) := by
  refine ⟨hf.surjective_dmapTo_of_smoothAt rfl, fun h => ?_⟩
  let e := (finBasis ℂ (ZTangent (f x))).equivFun
  obtain ⟨z, hz⟩ := ZTangent.exists_coords e.toLinearMap
  have hu := unramCoord_of_tangent (x := f x) z (fun D hD => by
    apply e.injective
    rw [map_zero]
    exact funext (fun i => (hz D i).symm.trans (hD i)))
  have he : (hf.germPull x).toRingHom = (hf.localPull x).toRingHom.comp
      (algebraMap (coords Y) _) := RingHom.ext fun a => (hf.localPull_germ x a).symm
  rw [hf.smoothAt_iff, he]
  refine (germ_formallyEtale _).formallySmooth.comp
    (RingHom.FormalCoord.formallySmooth_of_comp ?_ hu)
  rw [AlgHom.toRingHom_eq_coe, (hf.localPull x).comp_algebraMap]
  simp only [Function.comp_def, AlgHom.coe_toRingHom, localPull_germ]
  apply formalCoord_of_tangent hx
  intro v
  obtain ⟨D, rfl⟩ := e.surjective v
  obtain ⟨E, rfl⟩ := h D
  exact ⟨E, hz (hf.dmap x E)⟩

theorem zOpen_smoothAt (hf : Regular f) : ZOpen {x | hf.SmoothAt x} := by
  let := hf.pullAlgebra
  have : Algebra.FinitePresentation (coords Y) (coords X) :=
    RingHom.finitePresentation_algebraMap.mp hf.pull_finitePresentation
  have ho : IsOpen (Algebra.smoothLocus (coords Y) (coords X)) := Algebra.isOpen_smoothLocus
  let := zariski X
  exact ho.preimage (continuous_toSpec (X := X))

end Regular

open PrimeSpectrum in
private theorem smoothAt_image_aux (R : Type) {A : Type} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.FinitePresentation R A]
    (p : PrimeSpectrum A) (h : Algebra.IsSmoothAt R p.asIdeal) :
    ∃ s, IsOpen s ∧ comap (algebraMap R A) p ∈ s ∧ s ⊆ range (comap (algebraMap R A)) := by
  obtain ⟨a, ha, hs⟩ := Algebra.IsSmoothAt.exists_notMem_smooth R p.asIdeal
  have hfl : Module.Flat R (Localization.Away a) := Algebra.Smooth.flat ..
  refine ⟨range (comap (algebraMap R (Localization.Away a))),
    isOpenMap_comap_of_hasGoingDown_of_finitePresentation.isOpen_range, ?_⟩
  rw [IsScalarTower.algebraMap_eq R A (Localization.Away a), comap_comp,
    range_comp, localization_away_comap_range _ a]
  exact ⟨mem_image_of_mem _ ha, image_subset_range _ _⟩

namespace Regular

variable [Affine X] [ZFiniteType Y] [ZSeparated Y]

theorem exists_zOpen_of_smoothAt (hf : Regular f) (h : hf.SmoothAt x) :
    ∃ s, ZOpen s ∧ f x ∈ s ∧ s ⊆ range f := by
  let := hf.pullAlgebra
  have : Algebra.FinitePresentation (coords Y) (coords X) :=
    RingHom.finitePresentation_algebraMap.mp hf.pull_finitePresentation
  obtain ⟨s, ho, hmem, hsub⟩ := smoothAt_image_aux (coords Y) (toSpec x) h
  let := zariski Y
  refine ⟨toSpec ⁻¹' s, ho.preimage continuous_toSpec, ?_, ?_⟩
  · rw [mem_preimage, ← hf.comap_toSpec]
    exact hmem
  · rw [hf.range_eq_preimage_toSpec]
    exact preimage_mono hsub

theorem exists_zOpen_mem_of_surjective_dmap (hf : Regular f) (hx : ZSmoothAt x)
    (hs : Surjective (hf.dmap x)) :
    ∃ s, ZOpen s ∧ f x ∈ s ∧ s ⊆ range f :=
  hf.exists_zOpen_of_smoothAt ((hf.smoothAt_iff_surjective_dmap hx).mpr hs)

end Regular

/-! ## Rank theorem -/

open ZTangent

/-- One can prescribe any value of the differential for maps to affine space. -/
theorem exists_dmap_eq [ZFiniteType X] {ι : Type} [_root_.Finite ι]
    (L : ZTangent x →ₗ[ℂ] (ι → ℂ)) :
    ∃ (g : X → ι → ℂ) (hg : Regular g),
      ∀ D, piComplexEquiv (g x) (hg.dmap x D) = L D := by
  obtain ⟨z, hz⟩ := ZTangent.exists_coords L
  refine ⟨fun x i => (z i).val x, regular_pi (fun i => regular_coord _), fun D => ?_⟩
  funext i
  rw [piComplexEquiv_apply, deriv_pi_apply _ regular_id]
  convert hz D i
  rw [Regular.dmapTo_eval _ _ _ (regular_apply i), ZTangent.toDual_apply]
  rfl

namespace Regular

variable [Affine X] [ZFiniteType Y]

theorem rank_le_zdim (hf : Regular f) (hx : ZSmoothAt x) :
    finrank ℂ (LinearMap.range (hf.dmap x)) ≤ zdim (range f) := by
  let e := (finBasis ℂ (LinearMap.range (hf.dmap x))).equivFun
  obtain ⟨L, hL⟩ := e.toLinearMap.exists_extend
  obtain ⟨g, hg, hgd⟩ := exists_dmap_eq L
  have hd : Surjective ((hg.comp hf).dmap x) := by
    intro D
    obtain ⟨⟨_, E, rfl⟩, hE⟩ := e.surjective (piComplexEquiv _ D)
    refine ⟨E, (piComplexEquiv _).injective ?_⟩
    rw [← hE]
    refine (hgd (hf.dmap x E)).trans ?_
    exact LinearMap.congr_fun hL ⟨_, E, rfl⟩
  obtain ⟨s, ho, hm, hs⟩ := (hg.comp hf).exists_zOpen_mem_of_surjective_dmap hx hd
  have hc := zIrreducible_univ_pi_complex.zClosure_inter ho ⟨_, trivial, hm⟩
  rw [univ_inter, zClosure_univ] at hc
  have hn : zClosure (g '' range f) = univ := by
    rw [← range_comp]
    exact univ_subset_iff.mp (hc ▸ zClosure_mono hs)
  simpa using hg.card_le_zdim hn

theorem exists_zOpen_zdim_le_rank [Nonempty X] (hf : Regular f) :
    ∃ s, ZOpen s ∧ s.Nonempty ∧ ∀ x ∈ s,
      zdim (range f) ≤ finrank ℂ (LinearMap.range (hf.dmap x)) := by
  obtain ⟨g, hg, hd⟩ := exists_regular_dense (range_nonempty f)
  rw [← range_comp] at hd
  obtain ⟨s, ho, hne, hs⟩ := (hg.comp hf).exists_zOpen_surjective_dmap hd
  refine ⟨s, ho, hne, fun x hx => ?_⟩
  let p := (hg.dmap (f x)).comp (hf.dmap x).range.subtype
  have hp : Surjective p := by
    intro D
    obtain ⟨E, rfl⟩ := hs x hx D
    exact ⟨⟨_, E, rfl⟩, rfl⟩
  have h := LinearMap.finrank_le_finrank_of_surjective hp
  rw [(piComplexEquiv _).finrank_eq] at h
  simpa using h

/-- Rank theorem for smooth source. -/
theorem zdim_eq_rank [Nonempty X] (hf : Regular f) (h : ∀ x : X, ZSmoothAt x) :
    IsGreatest (range fun x => finrank ℂ (LinearMap.range (hf.dmap x))) (zdim (range f)) := by
  obtain ⟨s, _, ⟨x, hx⟩, hs⟩ := hf.exists_zOpen_zdim_le_rank
  refine ⟨⟨x, (hf.rank_le_zdim (h x)).antisymm (hs x hx)⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact hf.rank_le_zdim (h y)

end Regular

/-! ## Groups and orbits -/

section

variable [Group X] [RegularMul X]

private theorem dmap_mul_left_surjective (g x x' : X) (e : g * x = x') :
    Surjective ((regular_const.mul regular_id').dmapTo e) := by
  have e' : g⁻¹ * x' = x := by rw [← e, inv_mul_cancel_left]
  exact (Regular.dmapTo_leftInverse (regular_const.mul regular_id')
    (regular_const.mul regular_id') e' e (mul_inv_cancel_left g)).surjective

variable [Affine X] [ZFiniteType Y]

/-- For an orbit map (or left-equivariant map), every rank is the image dimension. -/
theorem Regular.rank_eq_zdim (hf : Regular f)
    (h : ∀ g : X, ∃ a : Y → Y, Regular a ∧ ∀ x, a (f x) = f (g * x))
    (e : f x = y) :
    finrank ℂ (LinearMap.range (hf.dmapTo e)) = zdim (range f) := by
  subst y
  apply (hf.rank_le_zdim (zSmoothAt_group x)).antisymm
  obtain ⟨⟨x', hx'⟩, _⟩ := hf.zdim_eq_rank zSmoothAt_group
  rw [← hx']
  let g := x' * x⁻¹
  have eg : g * x = x' := inv_mul_cancel_right _ _
  obtain ⟨a, ha, he⟩ := h g
  have ea : a (f x) = f x' := by rw [he, eg]
  have hle : LinearMap.range (hf.dmap x') ≤
      (LinearMap.range (hf.dmap x)).map (ha.dmapTo ea) := by
    rintro _ ⟨D, rfl⟩
    obtain ⟨E, rfl⟩ := dmap_mul_left_surjective _ _ _ eg D
    refine ⟨_, ⟨E, rfl⟩, ?_⟩
    rw [dmapTo_dmapTo, dmapTo_dmapTo]
    exact LinearMap.congr_fun (dmapTo_congr _ _ _ _ he) _
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le ..)

theorem finrank_tangent_group (x : X) : finrank ℂ (ZTangent x) = zdim (univ : Set X) := by
  have h := regular_id.rank_eq_zdim
    (fun g => ⟨_, regular_const.mul regular_id', fun _ => rfl⟩) (show id x = x from rfl)
  rw [regular_id.dmapTo_of_id (fun _ => rfl), LinearMap.range_id, range_id] at h
  simpa using h

theorem subsingleton_tangent_iff_finite (x : X) :
    Subsingleton (ZTangent x) ↔ _root_.Finite X := by
  rw [← finrank_zero_iff (R := ℂ), finrank_tangent_group, zdim_eq_zero_iff, finite_univ_iff]

end

end OAI.NumberTheory.Transcendence.Groups
