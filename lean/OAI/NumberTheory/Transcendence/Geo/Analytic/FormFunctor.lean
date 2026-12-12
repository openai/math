module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormChart
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormCx
public import OAI.NumberTheory.Transcendence.Geo.Analytic.PlotCat

/-! # Functorial cochain complex of global smooth forms

As contravariant functor on spaces, and presheaf on each space.
Includes product, conjugation and constants. Maps are `Form.pullCx`
and `Form.restrCx` respectively.

We keep the presheaf on opens somewhat separate from the functor
on all spaces. Identifying forms on `U ⊆ X` with forms on the space
`↥U` will use explicit (natural) isomorphisms. This makes the presheaf
terms definitionally forms on the indicated open set (same charts
for evaluation etc.).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

open CategoryTheory Opposite

namespace PlotCat

universe u
variable (k : Reg)

/-- Global smooth forms. -/
@[implicit_reducible] def forms : (PlotCat.{u} k)ᵒᵖ ⥤ Cx.{u} where
  obj X := Form.cx X.unop
  map f := Form.pullCx f.unop (fun x _ => (f.unop.regAt x).smoothAt) (fun _ _ => trivial)
  map_id _ := Form.pullCx_id
  map_comp f g := Form.pullCx_comp (U := ⊤) (V := ⊤) (W := ⊤)
    f.unop (fun x _ => (f.unop.regAt x).smoothAt)
    (fun _ _ => trivial) g.unop (fun x _ => (g.unop.regAt x).smoothAt) (fun _ _ => trivial)

theorem forms_obj (X : (PlotCat.{u} k)ᵒᵖ) :
    (forms k).obj X = Form.cx X.unop := rfl

theorem forms_map {X Y : (PlotCat.{u} k)ᵒᵖ} (f : X ⟶ Y) :
    (forms k).map f =
      Form.pullCx (U := ⊤) (V := ⊤) f.unop (fun x _ => (f.unop.regAt x).smoothAt) (fun _ _ => trivial) := rfl

instance : Cx.ScalarF ℂ (forms.{u} k) where
  scalar X := inferInstanceAs ((Form.cx X.unop).Scalar ℂ)
  linear _ := Form.pullCx_linear _ _ _

theorem forms_isGE (X : (PlotCat.{u} k)ᵒᵖ) :
    ((forms k).obj X).IsGE 0 := Form.cx_isGE

def formsCup : Cx.PairingF (forms.{u} k) (forms k) (forms k) where
  app X := Form.cup X.unop
  naturality _ := Form.pullCx_cup _ _ _

theorem formsCup_bilinear : (formsCup.{u} k).Bilinear ℂ :=
  fun _ => Form.cup_bilinear

def formsBar : Cx.NatX (forms.{u} k) (forms k) where
  app _ := Form.barCx
  naturality _ := (Form.barCx_pull _ _ _).symm

theorem formsBar_semi : (formsBar.{u} k).Semilinear (starRingEnd ℂ) :=
  fun _ => Form.barCx_semilinear

@[simp] theorem formsBar_twice :
    (formsBar.{u} k).comp (formsBar k) = .id _ :=
  Cx.NatX.ext fun _ => Form.barCx_twice

theorem formsBar_cup :
    (formsCup.{u} k).Maps (formsCup k) (formsBar k) (formsBar k) (formsBar k) :=
  fun _ => Form.barCx_cup

def formsUnit (X : (PlotCat.{u} k)ᵒᵖ) : Cx.single 0 ℂ ⟶ₖ (forms k).obj X :=
  Form.constCx X.unop

theorem formsUnit_naturality {X Y : (PlotCat.{u} k)ᵒᵖ} (f : X ⟶ Y) :
    ((forms k).map f).comp (formsUnit k X) = formsUnit k Y :=
  Form.pullCx_const _ _ _
theorem formsUnit_linear (X : (PlotCat.{u} k)ᵒᵖ) :
    (formsUnit k X).Linear ℂ := Form.constCx_linear

theorem formsUnit_cup (X : (PlotCat.{u} k)ᵒᵖ) :
    (Cx.single.mul ℂ).Maps ((formsCup k).app X)
      (formsUnit k X) (formsUnit k X) (formsUnit k X) :=
  Form.constCx_cup

theorem formsCup_dga (X : (PlotCat.{u} k)ᵒᵖ) :
    ((formsCup k).app X).DGA ((formsUnit k X).f 0 (Cx.single.mk 0 1)) := by
  change (Form.cup X.unop).DGA ((Form.constCx X.unop).f 0 _)
  rw [Form.constCx_one]
  exact Form.cup_dga

theorem formsBar_unit (X : (PlotCat.{u} k)ᵒᵖ) :
    ((formsBar k).app X).comp (formsUnit k X) =
      (formsUnit k X).comp (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom) :=
  Form.barCx_const

end PlotCat

namespace Form

variable {X : Type*} [TopologicalSpace X] [Plots X]
  {Y : Type*} [TopologicalSpace Y] [Plots Y] {U : Opens X} {V : Opens Y}

variable (X) in
/-- The presheaf of cochain complexes. -/
@[implicit_reducible] def presheaf : (Opens X)ᵒᵖ ⥤ Cx where
  obj U := cx X U.unop
  map i := restrCx i.unop.le
  map_id _ := restrCx_refl
  map_comp _ _ := (restrCx_comp ..).symm

instance : Cx.ScalarF ℂ (presheaf X) where
  scalar U := inferInstanceAs ((cx X U.unop).Scalar ℂ)
  linear _ := restrCx_linear _

theorem pullHom_bijective {f : X → Y} {hf : SmoothOn f U} {mf : MapsTo f U V}
    (h : Function.Bijective (pull f hf mf)) :
    (pullHom f hf mf).Bijective where
  injective := h.injective
  surjective := h.surjective
  lifts {i y} hy := by
    obtain ⟨b,hb⟩ := h.surjective y
    exact ⟨proj i b, hasDeg_proj i b,
      (proj_pull i b).symm.trans ((congrArg (proj i) hb).trans (HasDeg.proj_self hy))⟩

/-- Comparison openness vs. global on subtype. -/
def toSubtypeHom (U : Opens X) : (cdga X U).Hom (cdga U) :=
  pullHom Subtype.val (fun _ _ => regAt_subtype_val) (fun x _ => x.2)

theorem toSubtypeHom_bijective (U : Opens X) : (toSubtypeHom U).Bijective :=
  pullHom_bijective (toSubtype_bijective _)

def toSubtypeCx (U : Opens X) : cx X U ⟶ₖ cx U :=
  pullCx Subtype.val (fun _ _ => regAt_subtype_val) (fun x _ => x.2)

@[simp] theorem val_toSubtypeCx {i : ℤ} (x : (cx X U).E i) :
    val ((toSubtypeCx U).f i x) = toSubtype U (val x) := rfl

theorem toSubtypeCx_bijective (U : Opens X) (i : ℤ) :
    Function.Bijective ((toSubtypeCx U).f i) :=
  (toSubtypeHom_bijective U).component_bijective i

theorem toSubtypeCx_qiso (U : Opens X) : (toSubtypeCx U).Qiso :=
  Cx.Hom.qiso_of_bijective _ (toSubtypeCx_bijective U)

theorem toSubtypeCx_linear (U : Opens X) : (toSubtypeCx U).Linear ℂ :=
  pullCx_linear _ _ _

/-- Naturality even over a partially defined smooth map. -/
theorem toSubtypeCx_pull (f : X → Y) (hf : SmoothOn f U) (mf : MapsTo f U V)
    (g : U → V) (hg : ∀ x, SmoothAt g x) (e : ∀ x : U, f x = g x) :
    (toSubtypeCx U).comp (pullCx f hf mf) =
      (pullCx (V := ⊤) g (fun x _ => hg x) (fun _ _ => trivial)).comp (toSubtypeCx V) := by
  erw [toSubtypeCx, toSubtypeCx, ← pullCx_comp, ← pullCx_comp]
  exact pullCx_congr (fun x _ => e x)

end Form
end OAI.NumberTheory.Transcendence.Analytic
