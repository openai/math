module

public import OAI.NumberTheory.Transcendence.ModSh.Comparison
public import OAI.NumberTheory.Transcendence.TopSite.Coverage
public import OAI.NumberTheory.Transcendence.Geo.ModSh.TopMap
public import Mathlib.Topology.Sheaves.Module

/-!
# Comparison for restriction to opens

For a ring sheaf comparison `e : Realization R R'` on a topological
space and an open subset `U`, `e.overEquivalence U` compares concrete
modules on the subspace with Mathlib sheaves of modules on the slice
site. Compatible with restriction and unit object.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace Opposite

universe v w

variable {X : Type} [TopologicalSpace X]

namespace TopSite

/-- Image along the open inclusion. -/
abbrev includeOpens (U : Opens X) : Opens (↥U) ⥤ Opens X :=
  (Opens.isOpenEmbedding (X := TopCat.of X) U).isOpenMap.functor

variable (U : Opens X) (V : Opens U)

lemma includeOpens_le : (includeOpens U).obj V ≤ U := by
  rintro _ ⟨x, -, rfl⟩
  exact x.property

lemma mem_includeOpens (x : U) : (x : X) ∈ (includeOpens U).obj V ↔ x ∈ V :=
  Subtype.val_injective.mem_set_image

lemma mem_of_includeOpens {x : X} (hx : x ∈ (includeOpens U).obj V) :
    (⟨x, includeOpens_le U V hx⟩ : U) ∈ V :=
  (mem_includeOpens _ _ _).mp hx

end TopSite

open TopSite

namespace Sheets

variable {A : X → Type*}

/-- Sections of a restriction. -/
def secInclude (a : TopSheets A) (U : Opens X) (V : Opens U) :
    a.Sec ((includeOpens U).obj V) ≃ (a.onSet U).Sec V where
  toFun s :=
    (s.pullOpen (TopSite.val U)).res (homOfLE (fun x => (mem_includeOpens _ _ x).mpr))
  invFun t := mkSec _ (fun x hx =>
    t ⟨x, includeOpens_le U V hx.down⟩ ⟨mem_of_includeOpens _ _ hx.down⟩) (by
      apply good_of_pull (TopSite.val U)
      · intro W hW ho
        have e : Subtype.val '' ((TopSite.val U) ⁻¹' W) = W :=
          Set.image_preimage_eq_of_subset
            (by rw [Subtype.range_coe]; exact hW.trans (includeOpens_le U V))
        exact e ▸ U.isOpen.isOpenMap_subtype_val _ ho
      · exact t.good.res (homOfLE (fun x => (mem_includeOpens _ _ x).mp)))
  left_inv _ := rfl
  right_inv _ := rfl

end Sheets

namespace RingSh.Realization

variable {R : RingSh.{0, v} (TopSite X)} {R' : Sheaf (Opens.grothendieckTopology X) RingCat}
variable (e : Realization R R')

/-- Comparing the restrictions to an open. -/
def restrict (U : Opens X) :
    Realization (R.onSet U) ((Opens.sheafRestrict (X := TopCat.of X) U).obj R') where
  topology_eq := TopSite.topology_eq _
  app V :=
    (e.app ((includeOpens U).obj V)).trans
      { toEquiv := R.sheets.secInclude U V
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
  naturality {_ W} i x :=
    congrArg (R.sheets.secInclude U W)
      (e.naturality ((includeOpens U).map i) x)

def overEquivalence (U : Opens X) :
    ModSh.{0, v, w} (R.onSet U) ≌ SheafOfModules.{w} (R'.over U) :=
  (e.restrict U).modEquivalence.trans (Opens.sheafOfModulesEquivOver (X := TopCat.of X) U R').symm

def onSetFunctor (R : RingSh.{0, v} (TopSite X)) (U : Set X) :
    ModSh.{0, v, w} R ⥤ ModSh.{0, v, w} (R.onSet U) where
  obj M := M.onSet U
  map f := {
    stalk x := ModSh.Hom.stalk f x
    good := (TopSite.subtype U).pull_map (ModSh.Hom.good f) }
  map_id _ := rfl
  map_comp _ _ := rfl

def overRestrict (U : Opens X) :
    (e.modFunctor ⋙ SheafOfModules.overFunctor R' U) ⋙
      (Opens.sheafOfModulesEquivOver.{w} (X := TopCat.of X) U R').functor ≅
    onSetFunctor R U ⋙ (e.restrict U).modFunctor :=
  NatIso.ofComponents (fun M =>
    isoMk (fun V => {
      toEquiv := M.sheets.secInclude U V
      map_add' _ _ := rfl })
      (fun _ _ _ _ => rfl)
      (fun _ _ _ => rfl)) (fun _ => rfl)

def overCompare (U : Opens X) :
    onSetFunctor.{v, w} R U ⋙ (e.overEquivalence U).functor ≅
    e.modFunctor ⋙ SheafOfModules.overFunctor R' U :=
  let E := Opens.sheafOfModulesEquivOver.{w} (X := TopCat.of X) U R'
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (e.overRestrict U).symm E.inverse ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ E.unitIso.symm ≪≫ Functor.rightUnitor _

def overIso (U : Opens X) (M : ModSh R) :
    (e.overEquivalence U).functor.obj (M.onSet U) ≅ (e.modFunctor.obj M).over U :=
  (e.overCompare U).app M

variable {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{v}} (e : Realization R R')

def overUnitIso (U : Opens X) :
    (e.overEquivalence U).functor.obj (R.onSet U).self ≅ SheafOfModules.unit (R'.over U) :=
  e.overIso U R.self ≪≫ (SheafOfModules.overFunctor R' U).mapIso e.unitIso

end RingSh.Realization

end OAI.NumberTheory.Transcendence
