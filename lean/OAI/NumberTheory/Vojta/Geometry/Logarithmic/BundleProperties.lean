module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.BundleCriterion
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CrossingsDescent
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.RegularParameters
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Volume
import OAI.NumberTheory.Transcendence.LogFam.DifferentialSheaf
import OAI.NumberTheory.Transcendence.ModSh.TensorOperations
import OAI.NumberTheory.Transcendence.Geo.QC.Finite
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open scoped RingSh.Realization

namespace OAI.NumberTheory.Vojta.Geometry
namespace BoundaryProperties

variable {X : Scheme.{0}} {n : ℕ}

namespace Alt

variable {A P N N' : X.Modules}

def post (a : Alt A P n) (h : P ⟶ N) : Alt A N n where
  app U :=
    let l : Γ(P, U) →ₗ[Γ(X, U)] Γ(N, U) :=
      { (h.app U).hom with map_smul' := h.app_smul }
    l.compAlternatingMap (a.app U)
  natural {U V} i v :=
    (ConcreteCategory.congr_hom (h.mapPresheaf.naturality i.op).symm (a.app U v)).trans
      (congrArg (fun t => h.app V t) (a.natural i v))

lemma post_comp (a : Alt A P n) (h : P ⟶ N) (h' : N ⟶ N') :
    (a.post h).post h' = a.post (h ≫ h') := by
  ext; rfl

lemma post_id (a : Alt A P n) : a.post (𝟙 _) = a := by
  ext; rfl

def congrPost (j : N ≅ N') : Alt A N n ≃ Alt A N' n where
  toFun a := a.post j.hom
  invFun a := a.post j.inv
  left_inv a := by dsimp; rw [post_comp, j.hom_inv_id, post_id]
  right_inv a := by dsimp; rw [post_comp, j.inv_hom_id, post_id]

lemma post_bijective {P' : X.Modules} (i : P ≅ P') (j : N ≅ N') (a : Alt A P n)
    (ha : Function.Bijective (a.post (N := N))) :
    Function.Bijective ((a.post i.hom).post (N := N')) := by
  rw [← Function.Bijective.of_comp_iff _ (i.homCongr j).bijective]
  convert (congrPost j).bijective.comp ha using 1
  funext h
  change (a.post i.hom).post ((i.homCongr j) h) = (a.post h).post j.hom
  rw [post_comp, post_comp, i.homCongr_apply, i.hom_inv_id_assoc]

lemma exterior {P' : X.Modules} (i : P ≅ P') (a : Alt A P n)
    (ha : ∀ M, Function.Bijective (a.post (N := X.modFunctor.obj M))) :
    IsExterior A P' n := by
  let b := a.post i.hom
  refine ⟨b, fun N v => ?_⟩
  have hh : Function.Bijective (b.post (N := N)) :=
    post_bijective i (X.modEquivalence.counitIso.app N) a (ha _)
  obtain ⟨h, rfl⟩ := hh.surjective v
  exact ⟨h, fun _ _ => rfl, fun _ hh' => hh.injective (Alt.ext (funext fun U =>
    AlternatingMap.ext (hh' U)))⟩

end Alt

variable {M N : ModSh.{0, 0, 0} X.𝒪}

abbrev F (M : ModSh.{0, 0, 0} X.𝒪) := X.modFunctor.obj M

def ofSecAlt (a : M.SecAlt N (Fin n)) : Alt (F M) (F N) n where
  app U :=
    { toFun := a.app U
      map_update_add' := (a.app U).map_update_add'
      map_update_smul' v i c x := (a.app U).map_update_smul' v i (X.secEquiv U c) x
      map_eq_zero_of_eq' := (a.app U).map_eq_zero_of_eq' }
  natural i v := (a.naturality i v).symm

def toSecAlt (a : Alt (F M) (F N) n) : M.SecAlt N (Fin n) where
  app U :=
    { toFun := a.app U
      map_update_add' := (a.app U).map_update_add'
      map_update_smul' v i c x := by
        obtain ⟨c, rfl⟩ := (X.secEquiv U).surjective c
        exact (a.app U).map_update_smul' v i c x
      map_eq_zero_of_eq' := (a.app U).map_eq_zero_of_eq' }
  naturality i v := (a.natural i v).symm

def altEquiv : M.SecAlt N (Fin n) ≃ Alt (F M) (F N) n where
  toFun := ofSecAlt
  invFun := toSecAlt
  left_inv _ := rfl
  right_inv _ := rfl

lemma exterior {P : X.Modules} (i : F (M.exterior n) ≅ P) : IsExterior (F M) P n := by
  let a := ofSecAlt (M.wedgeSh n).toSecAlt
  refine Alt.exterior i a fun N => ?_
  have hf : Function.Bijective (X.modFunctor.map (X := M.exterior n) (Y := N)) :=
    ⟨X.modFunctor.map_injective, X.modFunctor.map_surjective⟩
  rw [← Function.Bijective.of_comp_iff _ hf]
  exact ((M.exteriorUniversal N n).trans altEquiv).bijective

lemma sections {U : X.Opens} {s : M.Raw} (hs : M.sheets.RegOn (U : Set X) s) :
    ∃ t : Γ(F M, U), ∀ x (hx : x ∈ U),
      X.modStalk M x ((F M).presheaf.germ U x hx t) = s x :=
  ⟨M.sheets.mkSec _ (Sheets.regOn_iff_good.mp hs), fun x hx => X.modStalk_germ M U x hx _⟩

open Topology Filter

lemma locFree (h : M.VBOfRank n) : LocFree (F M) n := by
  intro x
  obtain ⟨s, hs, e⟩ := ModSh.freeAt_iff_basis.mp (h x)
  have he : ∀ᶠ y : X in 𝓝 x, (∀ i, M.RegAt y (s i)) ∧
      ∃ b : Module.Basis (Fin n) (X.Os y) (M y), ∀ i, b i = s i y :=
    Eventually.and (eventually_all.mpr fun i => Sheets.RegAt.eventually (hs i)) e
  obtain ⟨U, hU, hO, hx⟩ := mem_nhds_iff.mp he
  choose t ht using fun i => sections (M := M) (U := ⟨U, hO⟩) (s := s i)
    (fun _ hy => (hU hy).1 i)
  refine ⟨⟨U, hO⟩, hx, t, fun y hy => ?_⟩
  obtain ⟨b, hb⟩ := (hU hy).2
  refine ⟨b.map (X.modStalk M y).symm, fun i => ?_⟩
  rw [Module.Basis.map_apply, hb, ← ht i y hy]
  exact (X.modStalk M y).symm_apply_apply _

lemma divisor {D : Set X} (hc : (boundaryIdeal D).IsCartier) :
    IsDivisorLine (boundaryIdeal D) (sheaf (boundaryLine D)) := by
  obtain ⟨t, ht⟩ := sections (M := (boundaryLine D).toMod) (U := ⊤) (s := boundarySection D)
    (fun x _ => (cuts_boundary hc).reg x)
  refine ⟨t, fun x => ⟨X.modStalk _ x, ?_⟩⟩
  have e : (X.modStalk (boundaryLine D).toMod x
      ((sheaf (boundaryLine D)).presheaf.germ ⊤ x trivial t) : X.Os x) =
      boundarySection D x := ht x _
  rw [e]
  exact ⟨(cuts_boundary hc).stalk x, (cuts_boundary hc).regular hc x⟩

open Scheme.IdealSheafData

lemma facts {k : Type} [Field k] [CharZero k] [IsIntegral X] [CompactSpace X]
    (π : X ⟶ Sp k) [IsProper π] : Facts π where
  snc D := by
    constructor
    · intro h
      have := h.smooth
      exact ⟨h.smooth, snc_iff_parameterSNC.mp h⟩
    · rintro ⟨_, h⟩
      exact snc_iff_parameterSNC.mpr h
  nc _ := nc_iff_parameterNC
  sncIdeal _ := parameterSNC_iff π
  ncIdeal _ := parameterNC_iff π
  coordinates _ := ⟨nc_iff_etaleLocallyCrossing, snc_iff_zariskiLocallyCrossing⟩
  geometric := by
    intro _ K _ _ _ X' p π' sq
    refine ⟨nc_iff_baseChange sq, fun I => ?_⟩
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    have : Smooth π' := MorphismProperty.of_isPullback (P := @Smooth) sq ‹Smooth π›
    rw [parameterNC_iff π, parameterNC_iff π',
      show ((I.comap p).support : Set X') = p ⁻¹' I.support from
        Set.ext (fun _ => mem_support_comap ..), ← nc_iff_baseChange sq]
    refine and_congr_right fun h => ?_
    rw [h.boundaryIdeal_baseChange sq]
    refine ⟨fun e => congrArg (fun J : X.IdealSheafData => J.comap p) e,
      fun e => ext_stalk fun x => ?_⟩
    have : Surjective (Sp.map (algebraMap k K)) :=
      ⟨fun _ => ⟨Classical.ofNonempty, Subsingleton.elim _ _⟩⟩
    have : Surjective p := MorphismProperty.of_isPullback (P := @Surjective) sq.flip this
    have : Flat p := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
    obtain ⟨y, rfl⟩ := p.surjective x
    exact ideal_map_injective p y (by rw [← stalk_comap, ← stalk_comap, e])
  subset _ := SNC.nc
  empty := ⟨snc_empty _, ((LineBundle.Isomorphic.refl _).mul boundaryLine_empty).trans
    (by rw [mul_one])⟩
  divisor _ h := ⟨(coe_support_boundaryIdeal _).trans h.isClosed.closure_eq,
    reduced_boundaryIdeal _, divisor h.isCartier⟩
  canonical := by
    intro
    obtain ⟨n, e⟩ := constRdim π
    have h := cotangent.vb e
    let x : X := Classical.ofNonempty
    exact ⟨n, F (cotangent π), by rw [← π.rdim_eq_dim x, e],
      ⟨_, Scheme.relativeDx_universal (LogSch.unitsMap_strict π)⟩,
      locFree h, exterior (X.modFunctor.mapIso h.detEquiv.toIso)⟩

end BoundaryProperties

public theorem logMeaning : LogMeaning := by
  intro _ _ _ _ _ π _
  have := QuasiCompact.compactSpace_of_compactSpace π
  exact BoundaryProperties.facts π

end OAI.NumberTheory.Vojta.Geometry
