module

public import OAI.NumberTheory.Transcendence.Site.Points
public import OAI.NumberTheory.Transcendence.Deep.Lisse.Basic
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits

/-!
# Exactness at arbitrary universe levels

`Sh` and `AbSh` embed fully faithfully in the ordinary sheaf
categories as the full subcategories with small enough stalks.
These are closed under finite limits and colimits, and the stalk
functors are exact and conservative. The abelian subcategory is
abelian.

We exploit the pullback-like setup:

    concrete sheaves -------> sheaves
          |                      |
          v                      v
    stalks in lower U ------> stalks in higher U

in which both horizontal arrows are fully faithful.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Limits

namespace ToposInterop

variable {C D A B : Type*}
variable [Category* C] [Category* D] [Category* A] [Category* B]
variable {ι : Type*}

structure BackAlong (F : C ⥤ D) (G : A ⥤ B) (P : ι → C ⥤ A) (Q : ι → D ⥤ B) where
  square i : F ⋙ Q i ≅ P i ⋙ G
  back X : (∀ i, G.essImage ((Q i).obj X)) → F.essImage X

namespace BackAlong

variable {F : C ⥤ D} {G : A ⥤ B} {P : ι → C ⥤ A} {Q : ι → D ⥤ B}
variable [F.Full] [F.Faithful] (h : BackAlong F G P Q)
include h

lemma joint (hq : JointlyReflectIsomorphisms Q) : JointlyReflectIsomorphisms P where
  isIso f hf := by
    rw [← isIso_iff_of_reflects_iso f F, hq.isIso_iff]
    intro i
    refine (NatIso.isIso_map_iff (h.square i) f).mpr ?_
    change IsIso (G.map ((P i).map f))
    infer_instance

section

variable [HasFiniteLimits A] [HasFiniteLimits D]
variable [PreservesFiniteLimits G] [∀ i, PreservesFiniteLimits (Q i)]

@[implicit_reducible]
def creates : CreatesFiniteLimits F := by
  constructor
  intro J _ _
  constructor
  intro K
  have e : F.essImage (limit (K ⋙ F)) := by
    refine h.back _ fun i => ⟨limit (K ⋙ P i), ⟨?_⟩⟩
    exact preservesLimitIso G _ ≪≫
      HasLimit.isoOfNatIso
        (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft K (h.square i).symm ≪≫
          (Functor.associator _ _ _).symm) ≪≫
      (preservesLimitIso (Q i) _).symm
  exact createsLimitOfFullyFaithfulOfIso _ e.choose_spec.some

lemma has : HasFiniteLimits C := by
  let := h.creates
  constructor
  intros
  exact hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape F

lemma preserves : PreservesFiniteLimits F := by
  let := h.creates
  infer_instance

lemma preservesP [G.Full] [G.Faithful] (i : ι) : PreservesFiniteLimits (P i) := by
  have := h.preserves
  have := preservesFiniteLimits_of_natIso (h.square i)
  constructor
  intro J _ _
  exact preservesLimitsOfShape_of_reflects_of_preserves (J := J) _ G

end

section

variable [HasFiniteColimits A] [HasFiniteColimits D]
variable [PreservesFiniteColimits G] [∀ i, PreservesFiniteColimits (Q i)]

@[implicit_reducible]
def createsCo : CreatesFiniteColimits F := by
  constructor
  intro J _ _
  constructor
  intro K
  have e : F.essImage (colimit (K ⋙ F)) := by
    refine h.back _ fun i => ⟨colimit (K ⋙ P i), ⟨?_⟩⟩
    exact preservesColimitIso G _ ≪≫
      HasColimit.isoOfNatIso
        (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft K (h.square i).symm ≪≫
          (Functor.associator _ _ _).symm) ≪≫
      (preservesColimitIso (Q i) _).symm
  exact createsColimitOfFullyFaithfulOfIso _ e.choose_spec.some

lemma hasCo : HasFiniteColimits C := by
  let := h.createsCo
  constructor
  intros
  exact hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape F

lemma preservesCo : PreservesFiniteColimits F := by
  let := h.createsCo
  infer_instance

lemma preservesPCo [G.Full] [G.Faithful] (i : ι) : PreservesFiniteColimits (P i) := by
  have := h.preservesCo
  have := preservesFiniteColimits_of_natIso (h.square i)
  constructor
  intro J _ _
  exact preservesColimitsOfShape_of_reflects_of_preserves (J := J) _ G

end
end BackAlong

variable [Preadditive C] [HasFiniteLimits C] [HasFiniteColimits C] [Abelian D]

@[implicit_reducible]
def abelianBack (F : C ⥤ D) [F.ReflectsIsomorphisms] [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Abelian C :=
  have : ∀ {X Y : C} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) := by
    intro X Y f
    rw [← isIso_iff_of_reflects_iso _ F]
    exact (Arrow.isIso_iff_isIso_of_isIso
      (Abelian.PreservesCoimageImageComparison.iso F f).hom).mpr (by infer_instance)
  Abelian.ofCoimageImageComparisonIsIso

end ToposInterop

open scoped ToposInterop

universe u v
variable {S : Site.{u}} {J : GrothendieckTopology S.Obj}

namespace Sh

variable (h : S.topology = J)

lemma ess_small (A : Sh.{u,max u v} S) (Z : S.pt → Type v)
    (e : ∀ p, A p ≃ Z p) :
    (Site.shFunctor.{u,v} S h).essImage (A.toSheaf h) := by
  let B : Sh S := ⟨_, A.sheets.reindex e⟩
  let f : A.Hom B := ⟨_, A.sheets.map_reindex e⟩
  let g : B.Hom A := ⟨_, A.sheets.map_reindex_symm e⟩
  refine ⟨B, ⟨{
    hom := ⟨{ app := fun _ => ↾g.comp, naturality := fun _ _ _ => rfl }⟩
    inv := ⟨{ app := fun _ => ↾f.comp, naturality := fun _ _ _ => rfl }⟩
    hom_inv_id := ?_
    inv_hom_id := ?_ }⟩⟩
  · ext U s; exact Sheets.Hom.ext (funext fun p => funext fun x => (e p).apply_symm_apply _)
  · ext U s; exact Sheets.Hom.ext (funext fun p => funext fun x => (e p).symm_apply_apply _)

def backStalk :
    ToposInterop.BackAlong (Site.shFunctor.{u,v} S h) uliftFunctor.{u}
      stalkFunctor (fun p => (Site.toPoint.{u,v} S h p).sheafFiber) where
  square p := (NatIso.ofComponents
    (fun A => (Equiv.ulift.trans (Equiv.ofBijective _ (A.bijective_toFiber h p))).toIso)
    (fun f => ConcreteCategory.hom_ext _ _ fun x => naturality_toFiber h p f x.down)).symm
  back X k := by
    choose Z e using k
    let A := S.assocSh X.obj
    let i := (S.eqvAssocSh h X).symm
    have e' (p : S.pt) : Nonempty (A p ≃ Z p) := by
      let f := (Site.toPoint.{u,v} S h p).sheafFiber (A := Type (max u v))
      exact ⟨(Equiv.ofBijective _ (A.bijective_toFiber h p)).trans
        (((f.mapIso i ≪≫ (e p).some.symm).toEquiv).trans Equiv.ulift)⟩
    obtain ⟨B,⟨j⟩⟩ := ess_small h A Z (fun p => (e' p).some)
    exact ⟨B,⟨j.trans i⟩⟩

end Sh

namespace AbSh

variable (h : S.topology = J)

lemma ess_small (A : AbSh.{u,max u v} S) (Z : S.pt → AddCommGrpCat.{v})
    (e : ∀ p, A.stalk p ≃+ Z p) :
    (Site.abFunctor.{u,v} S h).essImage (A.toSheaf h) := by
  let d := fun p => (e p).toEquiv
  have ha : (A.sheets.reindex d).Additive := by
    constructor
    · intro U
      exact (A.sheets.good_zero U).congr fun p _ => (map_zero (e p).symm).symm
    · intro U s t hs ht
      exact (Sheets.Good.add (a := A.sheets) hs ht).congr fun p _ =>
        (map_add (e p).symm _ _).symm
    · intro U s hs
      exact (Sheets.Good.neg (a := A.sheets) hs).congr fun p _ =>
        (map_neg (e p).symm _).symm
  let B : AbSh S := ⟨Z,_,ha⟩
  let f : A.Hom B := ⟨fun p => e p, A.sheets.map_reindex d⟩
  let g : B.Hom A := ⟨fun p => (e p).symm, A.sheets.map_reindex_symm d⟩
  refine ⟨B, ⟨{
    hom := ⟨{ app := fun U => AddCommGrpCat.ofHom (g.onSection (S.yon U.unop))
              naturality := fun _ _ _ => rfl }⟩
    inv := ⟨{ app := fun U => AddCommGrpCat.ofHom (f.onSection (S.yon U.unop))
              naturality := fun _ _ _ => rfl }⟩
    hom_inv_id := ?_
    inv_hom_id := ?_ }⟩⟩
  · ext U s; exact Sheets.Hom.ext (funext fun p => funext fun x => (e p).apply_symm_apply _)
  · ext U s; exact Sheets.Hom.ext (funext fun p => funext fun x => (e p).symm_apply_apply _)

def backStalk :
    ToposInterop.BackAlong (Site.abFunctor.{u,v} S h) AddCommGrpCat.uliftFunctor.{u}
      stalkFunctor (fun p => (Site.toPoint.{u,v} S h p).sheafFiber) where
  square p := (NatIso.ofComponents
    (fun A => (AddEquiv.ulift.trans (A.fiberAddEquiv h p)).toAddCommGrpIso)
    (fun f => ConcreteCategory.hom_ext _ _ fun x => naturality_toFiber h p f x.down)).symm
  back X k := by
    choose Z e using k
    let A := S.assocAb X.obj
    let i := (S.eqvAssocAb h X).symm
    have e' (p : S.pt) : Nonempty (A.stalk p ≃+ Z p) := by
      let f := (Site.toPoint.{u,v} S h p).sheafFiber (A := AddCommGrpCat.{max u v})
      exact ⟨(A.fiberAddEquiv h p).trans
        (((f.mapIso i ≪≫ (e p).some.symm).addCommGroupIsoToAddEquiv).trans AddEquiv.ulift)⟩
    obtain ⟨B,⟨j⟩⟩ := ess_small h A Z (fun p => (e' p).some)
    exact ⟨B,⟨j.trans i⟩⟩

end AbSh

namespace Sh

theorem jointIso_stalkFunctor (S : Site.{u}) :
    JointlyReflectIsomorphisms (stalkFunctor.{u,v} (S := S)) :=
  (backStalk.{u,v} (S := S) rfl).joint (S.jointIso_point_Type rfl)

instance (p : S.pt) : PreservesFiniteLimits (stalkFunctor.{u,v} p) :=
  (backStalk.{u,v} (S := S) rfl).preservesP p

instance (p : S.pt) : PreservesFiniteColimits (stalkFunctor.{u,v} p) :=
  (backStalk.{u,v} (S := S) rfl).preservesPCo p

instance (h : S.topology = J) : PreservesFiniteLimits (Site.shFunctor.{u,v} S h) :=
  (backStalk.{u,v} (S := S) h).preserves

instance (h : S.topology = J) : PreservesFiniteColimits (Site.shFunctor.{u,v} S h) :=
  (backStalk.{u,v} (S := S) h).preservesCo

end Sh

namespace AbSh

theorem jointIso_stalkFunctor (S : Site.{u}) :
    JointlyReflectIsomorphisms (stalkFunctor.{u,v} (S := S)) :=
  (backStalk.{u,v} (S := S) rfl).joint (S.jointIso_point_Ab rfl)

instance (p : S.pt) : PreservesFiniteLimits (stalkFunctor.{u,v} p) :=
  (backStalk.{u,v} (S := S) rfl).preservesP p

instance (p : S.pt) : PreservesFiniteColimits (stalkFunctor.{u,v} p) :=
  (backStalk.{u,v} (S := S) rfl).preservesPCo p

instance (h : S.topology = J) : PreservesFiniteLimits (Site.abFunctor.{u,v} S h) :=
  (backStalk.{u,v} (S := S) h).preserves

instance (h : S.topology = J) : PreservesFiniteColimits (Site.abFunctor.{u,v} S h) :=
  (backStalk.{u,v} (S := S) h).preservesCo

end AbSh

namespace ToposInterop

variable (S : Site.{u})

scoped instance : HasFiniteLimits (Sh.{u,v} S) :=
  (Sh.backStalk.{u,v} (S := S) rfl).has

scoped instance : HasFiniteColimits (Sh.{u,v} S) :=
  (Sh.backStalk.{u,v} (S := S) rfl).hasCo

scoped instance : Abelian (AbSh.{u,v} S) := by
  have := (AbSh.backStalk.{u,v} (S := S) rfl).has
  have := (AbSh.backStalk.{u,v} (S := S) rfl).hasCo
  exact abelianBack (S.abFunctor rfl)

end ToposInterop

namespace ToposInterop

/-- Check left exactness after composing with a conservative
family of left exact functors (e.g., stalks). -/
theorem checkLeftExact
    {C D : Type*} [Category* C] [Category* D]
    {ι : Type*} {E : ι → Type*} [∀ i, Category* (E i)]
    {P : ∀ i, D ⥤ E i} (hP : JointlyReflectIsomorphisms P)
    [∀ i, PreservesFiniteLimits (P i)] [HasFiniteLimits D]
    (F : C ⥤ D) (hF : ∀ i, PreservesFiniteLimits (F ⋙ P i)) :
    PreservesFiniteLimits F := by
  constructor
  intro J _ _
  constructor
  intro K
  refine ⟨fun {c} hc => ⟨hP.jointlyReflectsLimit fun i => ?_⟩⟩
  exact isLimitOfPreserves (F ⋙ P i) hc

theorem checkRightExact
    {C D : Type*} [Category* C] [Category* D]
    {ι : Type*} {E : ι → Type*} [∀ i, Category* (E i)]
    {P : ∀ i, D ⥤ E i} (hP : JointlyReflectIsomorphisms P)
    [∀ i, PreservesFiniteColimits (P i)] [HasFiniteColimits D]
    (F : C ⥤ D) (hF : ∀ i, PreservesFiniteColimits (F ⋙ P i)) :
    PreservesFiniteColimits F := by
  constructor
  intro J _ _
  constructor
  intro K
  refine ⟨fun {c} hc => ⟨hP.jointlyReflectsColimit fun i => ?_⟩⟩
  exact isColimitOfPreserves (F ⋙ P i) hc

end ToposInterop

end OAI.NumberTheory.Transcendence
