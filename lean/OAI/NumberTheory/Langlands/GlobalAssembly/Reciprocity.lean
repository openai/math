module

public import OAI.NumberTheory.Langlands.GlobalAssembly.Split.Tate
public import OAI.NumberTheory.Langlands.CFT.ExistenceAPI
import Mathlib.Topology.Baire.LocallyCompactRegular
import OAI.NumberTheory.Langlands.NormOneIdeleClassCompactness
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.OpenMapping

/-!
# Global reciprocity
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly

open Analysis.Langlands GroupTheory.Langlands

open CFT WeilAtlas

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

theorem component (x : IdeleClass F)
    (h : ∀ U : Subgroup (IdeleClass F), IsOpen (U : Set (IdeleClass F)) → x ∈ U) :
    x ∈ connectedComponent 1 := by
  let e := IdeleClass.splitEquiv F
  obtain ⟨⟨y,z⟩,rfl⟩ := e.surjective x
  let p : IdeleClass F →* IdeleClass.modOne F :=
    (MonoidHom.fst _ _).comp e.symm.toMonoidHom
  have c : Continuous p := continuous_fst.comp e.symm.continuous
  have hy : y ∈ connectedComponent 1 := by
    rw [connectedComponent_eq_iInter_isClopen]
    apply Set.mem_iInter.mpr
    rintro ⟨s,hs,h1⟩
    obtain ⟨U,u⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hs h1
    have m : p (e (y,z)) ∈ U := h (U.toSubgroup.comap p) (U.isOpen.preimage c)
    change (e.symm (e _)).1 ∈ U at m
    rw [e.symm_apply_apply] at m
    exact u m
  have : PreconnectedSpace (Multiplicative ℝ) := inferInstanceAs (PreconnectedSpace ℝ)
  have pre : PreconnectedSpace NNRealˣ :=
    negLogEquiv.symm.surjective.denseRange.preconnectedSpace negLogEquiv.symm.continuous
  rw [← map_one e]
  apply e.continuous.mapsTo_connectedComponent
  exact (isPreconnected_connectedComponent.prod isPreconnected_univ).subset_connectedComponent
    ⟨mem_connectedComponent,trivial⟩ ⟨hy,trivial⟩

abbrev pos (F : Type) [Field F] [NumberField F] : ClosureHom ℚ F :=
  ClosureHom.of (algebraMap ℚ F)

variable [GlobalFormation]

theorem norm_rec : NormRec := by
  intro F E _ _ _ _ f g comm
  obtain ⟨T⟩ := exists_atlas P (pack F)
  exact T.root.norm_equiv (G := pack E) ⟨arrow (ClosureHom.of f),g⟩ comm

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] {T : Root} (S : Split T K)

theorem Split.strict (f : ClosureHom F E) :
    (S.pin (pos F)).Strict (S.pin (f.comp (pos F))) (arrow f)
      (MotionArc.incl K f rfl).map.toMonoidHom := by
  refine ⟨rfl,fun x => congrArg S.incl
    (subtype_incl (i := arrow (pos F)) (j := arrow (f.comp (pos F))) f rfl x)⟩

variable [LocalFormation] [LocalReciprocity]

include S

theorem art_open : IsOpenQuotientMap (artGlobal F) := by
  have surj : Function.Surjective (artGlobal F) := by
    intro y
    obtain ⟨σ,rfl⟩ := TopAb.surjective_mk _ y
    obtain ⟨x,rfl⟩ := ZF.gal_surjective K (pos F) σ
    exact ⟨_,S.tate.artGlobal_cl (pos F) x⟩
  exact ⟨surj,(artGlobal F).continuous,
    (artGlobal F).toMonoidHom.isOpenMap_of_sigmaCompact surj (artGlobal F).continuous⟩

variable [GlobalExistence]

theorem art_ker : (artGlobal F).toMonoidHom.ker =
    Subgroup.connectedComponentOfOne (IdeleClass F) := by
  ext x
  change artGlobal F x = 1 ↔ x ∈ connectedComponent 1
  constructor
  · intro hx
    apply component
    intro U op
    obtain ⟨M,_,_,f,-,h⟩ := GlobalExistence.cofinal U op
    rw [← S.art (pos F)] at hx
    exact h ((S.pin _).norm_of_art_one (arrow (.of f)) _ hx)
  · intro hx
    have c : Continuous (artGlobal F) := (artGlobal F).continuous
    have := c.mapsTo_connectedComponent _ hx
    rwa [map_one,connectedComponent_eq_singleton] at this

theorem Split.reciprocity : GlobalReciprocity where
  isArtGlobal F _ _ := by rw [← S.art (pos F)]; exact S.isArt _
  isOpenQuotientMap_artGlobal _ := art_open S
  ker_artGlobal _ := art_ker S
  artGlobal_norm {F} _ _ _ _ _ f x := by
    rw [← S.art (pos F), ← S.art (f.comp (pos F))]
    exact (S.strict f).art_norm x
  artGlobal_map {F} _ _ _ _ _ f x := by
    rw [← S.art (pos F), ← S.art (f.comp (pos F))]
    exact (S.strict f).art_map x
  norm_pullback {F} _ _ _ _ _ f x σ := by
    rw [← S.art (pos F), ← S.art (f.comp (pos F))]
    exact (S.strict f).norm_pullback x σ

omit S in
theorem reciprocity : GlobalReciprocity := by
  obtain ⟨T⟩ := exists_atlas P Q
  obtain ⟨_,_,_,_,_,⟨U⟩⟩ := split_exists T
  exact U.reciprocity

end OAI.NumberTheory.Langlands.GlobalAssembly
