module

public import OAI.NumberTheory.Transcendence.ToposInterop.Hypercohomology
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-! Comparing with Mathlib's global sheaf cohomology. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Abelian ToposInterop Opposite

attribute [local implicit_reducible] Sh.const

universe u v

namespace ToposInterop

abbrev Ints : AddCommGrpCat.{v} := AddCommGrpCat.of (ULift ℤ)

variable {C : Type*} [Category* C] (J : GrothendieckTopology C)
variable [HasSheafify J AddCommGrpCat.{v}] [HasGlobalSectionsFunctor J AddCommGrpCat.{v}]

abbrev intSheaf : Sheaf J AddCommGrpCat.{v} :=
  (constantSheaf J AddCommGrpCat.{v}).obj Ints

def intCorep :
    (Sheaf.Γ J AddCommGrpCat.{v} ⋙ forget _).CorepresentableBy (intSheaf J) where
  homEquiv := ((constantSheafΓAdj J AddCommGrpCat.{v}).homEquiv _ _).trans
    (AddCommGrpCat.uliftZMultiplesAddEquiv _).toEquiv
  homEquiv_comp g f :=
    ConcreteCategory.congr_hom ((constantSheafΓAdj J AddCommGrpCat.{v}).homEquiv_naturality_right f g) (ULift.up 1)

lemma intCorep_res {X : Sheaf J AddCommGrpCat.{v}} (z : intSheaf.{v} J ⟶ X) (U : Cᵒᵖ) :
    X.ΓRes U ((intCorep J).homEquiv z) =
      z.hom.app U ((toSheafify J ((Functor.const _).obj Ints.{v})).app U (ULift.up 1)) :=
  ConcreteCategory.congr_hom (adj_res z U) (ULift.up 1)

end ToposInterop

variable {S : Site.{u}} {J : GrothendieckTopology S.Obj}

namespace ToposInterop

def globalRep (h : S.topology = J) :
    Represents.{u,v,0} h (Sh.const S Unit) (intSheaf.{max u v} J) where
  F := Sheaf.Γ J AddCommGrpCat.{max u v}
  additive := inferInstance
  e := AbSh.globalIso h
  r := intCorep J

end ToposInterop

namespace AbSh

def intEquiv (A : AbSh.{u,v} S) (h : S.topology = J) :
    (intSheaf.{max u v} J ⟶ A.toSheaf h) ≃+ A.Sections :=
  (corepAdd (intCorep J) (A.toSheaf h)).trans
    ((globalIso h).app A).symm.addCommGroupIsoToAddEquiv

lemma intEquiv_spec (A : AbSh.{u,v} S) (h : S.topology = J)
    (z : intSheaf.{max u v} J ⟶ A.toSheaf h) :
    (globalIso h).hom.app A (A.intEquiv h z) = (intCorep J).homEquiv z :=
  ConcreteCategory.congr_hom ((globalIso h).app A).inv_hom_id _

lemma intEquiv_eval (A : AbSh.{u,v} S) (h : S.topology = J)
    (z : intSheaf.{max u v} J ⟶ A.toSheaf h) (U : S.Objᵒᵖ) :
    A.globalCone.π.app U (A.intEquiv h z) =
      z.hom.app U ((toSheafify J ((Functor.const _).obj Ints.{max u v})).app U (ULift.up 1)) := by
  exact (ConcreteCategory.congr_hom (A.globalIso_res h U) (A.intEquiv h z)).symm.trans
    ((congrArg ((A.toSheaf h).ΓRes U) (A.intEquiv_spec h z)).trans (intCorep_res J z U))

lemma globalCone_ext (A : AbSh S) {s t : A.Sections}
    (e : ∀ U, A.globalCone.π.app U s = A.globalCone.π.app U t) :
    s = t :=
  Sheets.Hom.ext (funext fun p => funext fun _ => by
    obtain ⟨U,⟨x⟩⟩ := S.inhabited p
    exact congrArg (fun y : A.sheets.Sec U => y.app p x) (e (op U)))

lemma isSection_intEquiv (A : AbSh.{u,v} S) (h : S.topology = J)
    (z : intSheaf.{max u v} J ⟶ A.toSheaf h) :
    (globalRep.{u,v} h).IsSection (A.intEquiv h z) z := by
  intro B f
  apply B.globalCone_ext
  intro U
  change B.globalCone.π.app U (B.intEquiv h (z ≫ f.toMap h)) =
    (f.toMap h).hom.app U (A.globalCone.π.app U (A.intEquiv h z))
  rw [intEquiv_eval, intEquiv_eval]
  rfl

/-- Comparison with Mathlib's global sheaf cohomology. -/
def toSheafH (A : AbSh.{u,v} S) (h : S.topology = J) (n : ℕ) :
    A.H n ≃+ Sheaf.H.{max u v} (A.toSheaf h) n :=
  (globalRep.{u,v} h).toExt A n

lemma toSheafH_naturality {A B : AbSh.{u,v} S} (f : A.Hom B) (h : S.topology = J) (n : ℕ) (x) :
    B.toSheafH h n (f.H n x) =
      Sheaf.H.map ((S.abFunctor h).map f) n (A.toSheafH h n x) :=
  (globalRep.{u,v} h).toExt_naturality f n x

lemma toSheafH_hZero (A : AbSh.{u,v} S) (h : S.topology = J) (s : A.Sections) :
    A.toSheafH h 0 (A.hZero s) = Ext.mk₀ ((A.intEquiv h).symm s) := by
  obtain ⟨z,rfl⟩ := (A.intEquiv h).surjective s
  rw [AddEquiv.symm_apply_apply]
  exact (globalRep.{u,v} h).toExt_hZero _ _ (A.isSection_intEquiv h z)

lemma addEquiv₀_toSheafH (A : AbSh.{u,v} S) (h : S.topology = J) (x : A.H 0) :
    A.intEquiv h (Ext.addEquiv₀ (A.toSheafH h 0 x)) = A.hZero.symm x := by
  obtain ⟨s,rfl⟩ := A.hZero.surjective x
  rw [AddEquiv.symm_apply_apply]
  apply (A.intEquiv h).symm.injective
  rw [AddEquiv.symm_apply_apply, toSheafH_hZero]
  exact Ext.addEquiv₀.apply_symm_apply _

lemma equiv₀_toSheafH (A : AbSh.{u,v} S) (h : S.topology = J) {T : S.Obj} (hT : Limits.IsTerminal T)
    (x : A.H 0) :
    Sheaf.H.equiv₀ (A.toSheaf h) hT (A.toSheafH h 0 x) =
      A.globalCone.π.app (op T) (A.hZero.symm x) := by
  rw [← A.addEquiv₀_toSheafH h x, intEquiv_eval]
  rfl

end AbSh
end OAI.NumberTheory.Transcendence
