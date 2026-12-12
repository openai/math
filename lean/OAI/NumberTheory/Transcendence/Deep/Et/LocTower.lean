module

public import OAI.NumberTheory.Transcendence.Deep.Et.Loc
public import OAI.NumberTheory.Transcendence.Geo.Limit.Rings

/-! # Neighborhood tower of strict localization

View the affine étale neighborhood system as a good tower of schemes for
application of the continuity theorems.

* `x.locTower` indexed by `WithTop x.Idx`
* `x.locProj i` projection **to X**. At top: `x.locMap`.
* `x.locLiftAt i` distinguished lift to the i-th object; its span (over
  the localization) is the transition from the top.
* For stages (`i : x.LocStage`) the projection is étale and we also
  have `x.locChart i`.
For defeq between `x.locTower.obj ⊤` and `x.loc` etc., consider
`attribute [local implicit_reducible] WithTop.recTopCoe`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.OverPoint

open CategoryTheory AlgebraicGeometry Spread

attribute [local implicit_reducible] WithTop.recTopCoe

variable {X Y : Scheme.{0}} (x : X.GeomPt)

abbrev stageRingTower : RingTower x.Idx where
  obj i := CommRingCat.of (x.basis.ring i)
  map h := CommRingCat.ofHom (x.stageMap _ _ h)
  map_refl i := congrArg CommRingCat.ofHom (x.stageMap_id i)
  map_comp h k := congrArg CommRingCat.ofHom (x.stageMap_comp h k)

@[implicit_reducible]
def locRingTower : RingTower (WithTop x.Idx) :=
  x.stageRingTower.withTop (A := CommRingCat.of x.O)
    (fun i => CommRingCat.ofHom (x.ofStage i))
    (fun _ _ h => congrArg CommRingCat.ofHom (RingHom.ext (x.ofStage_stageMap h)))

instance : x.locRingTower.Good :=
  RingTower.good_withTop _ _ _ x.exists_ofStage (fun _ _ _ => x.ofStage_eq)

abbrev locTower : Tower (WithTop x.Idx) := x.locRingTower.spec

abbrev LocStage := Stage (WithTop x.Idx)

example : x.locTower.Good := inferInstance

lemma locTower_obj_top : x.locTower.obj ⊤ = x.loc := rfl
lemma locTower_obj_coe (i : x.Idx) :
    x.locTower.obj i = Sp (x.basis.ring i) := rfl

lemma locTower_map_top (i : x.Idx) :
    x.locTower.map (le_top (a := (i : WithTop x.Idx))) = x.proj i := rfl
lemma locTower_map_coe {i j : x.Idx} (h : (i : WithTop x.Idx) ≤ j) :
    x.locTower.map h = x.basis.trans (WithTop.coe_le_coe.mp h) :=
  x.spMap_stageMap _

@[implicit_reducible]
def locProj : (i : WithTop x.Idx) → (x.locTower.obj i ⟶ X) :=
  WithTop.recTopCoe x.locMap x.basis.map

lemma locProj_top : x.locProj ⊤ = x.locMap := rfl
lemma locProj_coe (i : x.Idx) : x.locProj i = x.basis.map i := rfl

@[reassoc (attr := simp)] lemma locProj_nat {i j : WithTop x.Idx} (h : i ≤ j) :
    x.locTower.map h ≫ x.locProj i = x.locProj j := by
  cases i using WithTop.recTopCoe with
  | top =>
    cases j using WithTop.recTopCoe with
    | top => rw [Tower.map_refl, Category.id_comp]
    | coe j => exact (WithTop.not_top_le_coe _ h).elim
  | coe i =>
    cases j using WithTop.recTopCoe with
    | top => exact x.proj_map i
    | coe j =>
      rw [locTower_map_coe]
      exact x.basis.trans_map _

lemma locProj_etale {i : WithTop x.Idx} (hi : i ≠ ⊤) : Etale (x.locProj i) := by
  obtain ⟨j,rfl⟩ := WithTop.ne_top_iff_exists.mp hi
  exact x.basis.et j

instance (i : x.LocStage) : Etale (x.locProj i) :=
  x.locProj_etale i.property

instance (i : WithTop x.Idx) : StrictUniqueLift (x.locProj i) := by
  by_cases h : i = ⊤
  · rw [h, locProj_top]
    infer_instance
  · have := x.locProj_etale h
    infer_instance

@[implicit_reducible]
def locLiftAt : (i : WithTop x.Idx) → x.Lift (x.locProj i) :=
  WithTop.recTopCoe x.locLift x.basis.pt

lemma locLiftAt_top : x.locLiftAt ⊤ = x.locLift := rfl
lemma locLiftAt_coe (i : x.Idx) : x.locLiftAt i = x.basis.pt i := rfl

@[reassoc (attr := simp)] lemma locPt_locTower (i : WithTop x.Idx) :
    x.locPt.hom ≫ x.locTower.map (le_top : i ≤ ⊤) = (x.locLiftAt i).hom := by
  cases i using WithTop.recTopCoe with
  | top => rw [Tower.map_refl]; exact Category.comp_id _
  | coe i => exact x.locPt_proj i

@[reassoc (attr := simp)] lemma locLiftAt_map {i j : WithTop x.Idx} (h : i ≤ j) :
    (x.locLiftAt j).hom ≫ x.locTower.map h = (x.locLiftAt i).hom := by
  rw [← locPt_locTower, Category.assoc, Tower.map_comp, locPt_locTower]

lemma span_locLiftAt (i : WithTop x.Idx) :
    (x.locLiftAt i).span = x.locTower.map le_top :=
  ((x.locLiftAt i).eq_span _ (x.locProj_nat _) (x.locPt_locTower i)).symm

abbrev locChart (i : x.LocStage) : X.EtChart := .of (x.locProj i)

abbrev locChartMap {i j : x.LocStage} (h : i ≤ j) : x.locChart j ⟶ x.locChart i :=
  ⟨_, x.locProj_nat h⟩

lemma locTower_factor {f : Y ⟶ X} [Etale f] (t : x.Lift f) :
    ∃ (i : x.LocStage) (g : x.locTower.obj i ⟶ Y),
      g ≫ f = x.locProj i ∧ (x.locLiftAt i).hom ≫ g = t.hom := by
  obtain ⟨i,g,h,e⟩ := x.basis.exists_factor t
  exact ⟨⟨↑i, WithTop.coe_ne_top⟩, g, h, e⟩

lemma locTower_dominates (i : x.LocStage) {f : Y ⟶ x.locTower.obj i} [Etale f]
    (t : (x.locLiftAt i).up.Lift f) :
    ∃ (j : x.LocStage) (h : i ≤ j) (g : x.locTower.obj j ⟶ Y),
      g ≫ f = x.locTower.map h ∧ (x.locLiftAt j).hom ≫ g = t.hom := by
  obtain ⟨i,hi⟩ := i
  obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp hi
  obtain ⟨j,h,g,k,l⟩ := x.basis.dominates i f t
  exact ⟨⟨↑j, WithTop.coe_ne_top⟩, WithTop.coe_le_coe.mpr h, g,
    k.trans (x.locTower_map_coe _).symm,l⟩

lemma locChart_factor {U : X.EtChart} (t : x.Lift U.hom) :
    ∃ (i : x.LocStage) (g : x.locChart i ⟶ U), (x.locLiftAt i).res g = t := by
  obtain ⟨i,g,k,l⟩ := x.locTower_factor t
  exact ⟨i, ⟨g,k⟩, Lift.ext l⟩

end OAI.NumberTheory.Transcendence.OverPoint
