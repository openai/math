module

public import OAI.NumberTheory.Langlands.NSASpool
public import OAI.NumberTheory.Langlands.UFrame.ProdTensor

/-!
# Germ version of the bounded sequence category

`germ` and `spool` have definitionally the same objects (and masses). The strict
tensor functor `toGerm` exhibits the former as quotient by eventual equality of
arrows; tensor functors invariant under this relation descend (`germLift`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open CategoryTheory.Langlands

open Filter
open scoped Ac

variable {I : Type*} (U : UFrame I) {N : I → Ac} [∀ i, Tensor (N i)]
  (S : ∀ i, SpoolData (N i))

@[instance_reducible]
def germSub : FullSub (U.prodCat N) where
  mem X := (U.spoolSub' S).mem X
  zero := (U.spoolSub' S).zero
  add := (U.spoolSub' S).add

/-- The bounded germ category. -/
abbrev germ : Ac := (U.germSub S).cat

instance : (U.germSub S).UnitClosed where
  unit := FullSub.UnitClosed.unit (P := U.spoolSub' S)

instance : (U.germSub S).MulClosed where
  mul := FullSub.MulClosed.mul (P := U.spoolSub' S)

def germMass : SpoolData (U.germ S) where
  mass X := (U.spoolMass S).mass X
  nonneg := (U.spoolMass S).nonneg
  zero := (U.spoolMass S).zero
  add := (U.spoolMass S).add
  one := (U.spoolMass S).one
  mul := (U.spoolMass S).mul

/-- Recover an object of `spool`. -/
@[instance_reducible]
def ungerm : U.germ S → U.spool S := fun X => X

/-- Germ projection. -/
@[instance_reducible]
def toGerm : TFun (U.spool S) (U.germ S) where
  obj X := X
  map {X Y} f := (U.prodQ N).map (X := X.1) (Y := Y.1) f
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat _ _ := StrictTFun.mul_nat rfl
  assoc _ _ _ := StrictTFun.assoc rfl
  braid _ _ := StrictTFun.braid rfl
  lunit _ := StrictTFun.lunit rfl
  runit _ := StrictTFun.runit rfl

@[simp] theorem toGerm_ungerm (X : U.germ S) : U.toGerm S (U.ungerm S X) = X := rfl
@[simp] theorem ungerm_toGerm (X : U.spool S) : U.ungerm S (U.toGerm S X) = X := rfl
@[simp] theorem mass_toGerm (X : U.spool S) :
    (U.germMass S).mass (U.toGerm S X) = (U.spoolMass S).mass X := rfl

lemma toGerm_map_eq {X Y : U.spool S} {f g : Mor X Y} :
    (U.toGerm S).map f = (U.toGerm S).map g ↔
      ∀ᶠ i in U.f, (U.spoolEval S i).map f = (U.spoolEval S i).map g :=
  U.cls_eq

lemma exists_toGerm {X Y : U.germ S} (f : Mor X Y) :
    ∃ a : Mor (U.ungerm S X) (U.ungerm S Y), (U.toGerm S).map a = f := by
  obtain ⟨a, ha⟩ := U.arrow_surjective X.1 Y.1 f
  exact ⟨U.spoolMor S _ _ a, ha⟩

lemma toGerm_full : (U.toGerm S).toAF.Full := fun _ _ f => U.exists_toGerm S f

section Lift

variable {D : Ac}

/-- Condition for descending from `spool` to `germ`. -/
def GermInvariant (F : AF (U.spool S) D) : Prop :=
  ∀ {X Y : U.spool S} (f g : Mor X Y),
    (∀ᶠ i in U.f, (U.spoolEval S i).map f = (U.spoolEval S i).map g) → F.map f = F.map g

/-- Additive functors descend. -/
@[instance_reducible]
def germLiftAF (F : AF (U.spool S) D) (h : U.GermInvariant S F) : AF (U.germ S) D where
  obj X := F (U.ungerm S X)
  map {X Y} f := Germ.lift (U := U)
    (fun a => F.map (U.spoolMor S (U.ungerm S X) (U.ungerm S Y) a)) (fun _ _ => h _ _) f
  map_aid X := F.map_aid (U.ungerm S X)
  map_seq f g := by
    obtain ⟨f, rfl⟩ := U.exists_toGerm S f
    obtain ⟨g, rfl⟩ := U.exists_toGerm S g
    exact F.map_seq f g
  map_add f g := by
    obtain ⟨f, rfl⟩ := U.exists_toGerm S f
    obtain ⟨g, rfl⟩ := U.exists_toGerm S g
    exact F.map_add f g

variable [Tensor D] (F : TFun (U.spool S) D) (h : U.GermInvariant S F.toAF)

/-- Tensor functors descend. -/
@[instance_reducible]
def germLift : TFun (U.germ S) D where
  toAF := U.germLiftAF S F.toAF h
  mul X Y := F.mul (U.ungerm S X) (U.ungerm S Y)
  unit := F.unit
  mul_nat f g := by
    obtain ⟨f, rfl⟩ := U.exists_toGerm S f
    obtain ⟨g, rfl⟩ := U.exists_toGerm S g
    exact F.mul_nat f g
  assoc X Y Z := F.assoc X Y Z
  braid X Y := F.braid X Y
  lunit X := F.lunit X
  runit X := F.runit X

@[simp] lemma germLift_toGerm (X : U.spool S) :
    U.germLift S F h (U.toGerm S X) = F X := rfl

lemma germLift_toGerm_map {X Y : U.spool S} (f : Mor X Y) :
    (U.germLift S F h).map ((U.toGerm S).map f) = F.map f := rfl

end Lift

end OAI.NumberTheory.Langlands.UFrame
